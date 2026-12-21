import Proof.Fel.Promote

/-! # Loading the image in order, with the first repeated key as the error -/

namespace FelProof.Live

open Aeneas Aeneas.Std Result RustTime EventProof DaysExecutor

abbrev Reply (α : Type) := core.result.Result α scalar.ExecutionError

variable {H M I F S A : Type} (c : Store H M) (m : Mark)

/-- Interface of the three closures in initial_event_queue. The last
    closure calls the extracted insert_with on the queue it captures.
    No condition here predicts whether an insertion succeeds. -/
structure Loader (I F S A : Type) (c : Store H M) (m : Mark) where
  next : core.ops.function.FnMut I Unit (Option Raw)
  fresh : core.ops.function.FnMut F event.EventKey Bool
  put : core.ops.function.FnMut S Raw (Reply Unit)
  source : I → List Raw
  seen : F → List EventKey
  queue : S → Queue H M
  alloc : Allocate A H M
  env : A
  vacant : Allocates c m alloc env
  read : ∀ it, ∃ it', next.call_mut it () = ok ((source it).head?, it') ∧
      source it' = (source it).tail
  check : ∀ f k, ∃ f', fresh.call_mut f k = ok (decide (key k ∉ seen f), f') ∧
      (key k ∉ seen f → (seen f').Perm (key k :: seen f))
  bind : ∀ s a result out,
    fel.ScalarFutureEvents.insert_with c.heap c.map alloc (queue s) a env = ok (result, out) →
    ∃ s', put.call_mut s a = ok (result, s') ∧ queue s' = out

def Loaded (s : Queue H M) (reply : Reply Unit) (expected : Except EventKey (List Event)) : Prop :=
  match expected with
  | .ok p => reply = .Ok () ∧ ∃ q, c.view m s q ∧ Rep q p ∧ q.base = 0
  | .error j => ∃ k, reply = .Err (.DuplicateEventKey k) ∧ key k = j

theorem load_loop (l : Loader I F S A c m) (xs : List Raw) (it : I) (f : F) (s : S)
    (input : l.source it = xs) (q : Layout) (p : List Event)
    (view : c.view m (l.queue s) q) (rep : Rep q p) (zero : q.base = 0)
    (seen : (l.seen f).Perm (p.map Event.key)) (size : xs.length + p.length ≤ Usize.max) :
    ∃ result out, scalar.load_events_loop l.next l.fresh l.put it f s = ok (result, out) ∧
      Loaded c m (l.queue out) result
        ((xs.map (project m)).foldlM (fun ps e => FelSpec.insert e ps) p) := by
  induction xs generalizing it f s q p with
  | nil =>
    obtain ⟨_, read, _⟩ := l.read it
    rw [scalar.load_events_loop.eq_1, read, input]
    exact ⟨.Ok (), s, by simp, rfl, q, view, rep, zero⟩
  | cons a xs ih =>
    obtain ⟨it', read, rest⟩ := l.read it
    obtain ⟨f', test, more⟩ := l.check f a.key
    simp only [input, List.tail_cons] at rest
    rw [scalar.load_events_loop.eq_1, read, input, List.head?_cons, bind_ok,
      List.map_cons, List.foldlM_cons]
    by_cases hit : key a.key ∈ p.map Event.key
    · have before := seen.mem_iff.mpr hit
      rw [FelSpec.insert, ite_eq_left (show (project m a).key ∈ p.map Event.key from hit)]
      refine ⟨.Err (.DuplicateEventKey a.key), s, ?_, a.key, rfl, rfl⟩
      simp [test, before]
    · have fresh := mt seen.mem_iff.mp hit
      simp only [List.length_cons] at size
      obtain ⟨out, after, call, placed, valid, floor⟩ :=
        insert_refines c m l.alloc l.env l.vacant (l.queue s) q a p view rep
          (by rw [zero]; exact Nat.zero_le _) (by omega) hit
      obtain ⟨s', insert, state⟩ := l.bind _ _ _ _ call
      have perm := insertEvent_perm_cons (project m a) p
      have keys := ((more fresh).trans (seen.cons _)).trans (perm.map Event.key).symm
      have len := perm.length_eq
      rw [List.length_cons] at len
      obtain ⟨result, final, loop, done⟩ := ih it' f' s' rest after _
        (by rw [state]; exact placed) valid (by omega) keys (by omega)
      rw [(insert_fresh (e := project m a) rep.valid hit).1]
      refine ⟨result, final, ?_, done⟩
      simp [test, fresh, insert, core.result.Result.Insts.CoreOpsTry.branch, loop]

/-- This covers arbitrary order and both capacity choices. The initial
    queue has empty containers and a zero floor. The bound is supplied by
    the length of the initial slice. -/
theorem load_events (l : Loader I F S A c m) (it : I) (f : F) (s : S)
    (view : c.view m (l.queue s) (empty (l.source it).length))
    (seen : l.seen f = []) (size : (l.source it).length ≤ Usize.max) :
    ∃ result out, scalar.load_events l.next l.fresh l.put it f s = ok (result, out) ∧
      Loaded c m (l.queue out) result (FelSpec.load ((l.source it).map (project m))) := by
  exact load_loop c m l _ it f s rfl _ [] view (empty_rep _)
    (by simp [Layout.base, empty]; split <;> rfl) (by simp [seen]) (by simpa using size)

/-- The set is checked before the heap, so even two ordinary events
    with different bodies and a shared full key are refused immediately. -/
theorem loader_duplicate_iff (l : Loader I F S A c m) (it : I) (f : F) (s : S)
    (view : c.view m (l.queue s) (empty (l.source it).length))
    (seen : l.seen f = []) (size : (l.source it).length ≤ Usize.max) :
    (∃ k out, scalar.load_events l.next l.fresh l.put it f s =
      ok (.Err (.DuplicateEventKey k), out)) ↔ ¬ (keys (l.source it)).Nodup := by
  obtain ⟨result, out, call, done⟩ := load_events c m l it f s view seen size
  let es := (l.source it).map (project m)
  have fit : ∀ e ∈ es, e.key.timeNs < 2^64 := by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact fits _ _
  have eq := load_refines es fit
  rw [call, ← project_keys m, ← load_duplicate_iff es fit]
  change Loaded c m _ result (FelSpec.load es) at done
  cases h : FelSpec.load es with
  | ok p =>
    rw [h] at done eq
    obtain ⟨rfl, _⟩ := done
    cases hl : load es <;> rw [hl] at eq
    · contradiction
    · simp
  | error j =>
    rw [h] at done eq
    obtain ⟨k, rfl, _⟩ := done
    cases hl : load es <;> rw [hl] at eq
    · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨k, out, rfl⟩⟩
    · contradiction

end FelProof.Live
