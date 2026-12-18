import Proof.Pfc.Control

open PfcControl DaysExecutor

private def pause (node : Nat) : Frame := ⟨7, 10, node, 6, 42, ⟨13, 3, true⟩⟩
private def resume (node : Nat) : Frame := { pause node with header := ⟨13, 3, false⟩ }

private def port : Port :=
  { mask := ({} : LeanGuard.Days.Semantics.Pfc.PauseMask).insert 3 [1, 4] |>.insert 5 [2]
    waiting := [⟨100, 5⟩, ⟨101, 3⟩, ⟨102, 3⟩]
    busy := none, ready := false, cursor := 16 }

private def one := (step .switch port (resume 1)).port
private def free := step .switch one (resume 4)

#guard (step .switch port (pause 1)).record.after == [1, 4]
#guard (step .switch port (pause 3)).record.after == [1, 3, 4]
#guard (step .switch port (pause 3)).children.isEmpty
#guard (step .switch port (resume 9)).record.after == [1, 4]
#guard (step .switch { port with mask := ∅ } (resume 1)).record.after == []
#guard (step .switch { port with mask := ∅ } (resume 1)).children.isEmpty
#guard (step .switch port (resume 1)).children == []
#guard free.children == [⟨⟨10, 2, 7, 16⟩, 7, .txReady, 101, false⟩]
#guard free.port.ready && free.port.cursor == 17
#guard (step .switch { free.port with ready := false } (resume 4)).children == []
#guard (step .switch { one with busy := some 10 } (resume 4)).children == []
#guard (step .switch { one with ready := true } (resume 4)).children == []
#guard (step .switch { one with waiting := [⟨100, 5⟩] } (resume 4)).children == []

-- A timer at the inclusive stop, a different class, a timer beyond the
-- stop and a future anchor. Emission order differs from time order.
private def pairs : List Parked :=
  [⟨2, 3, 200, 2, 4⟩, ⟨3, 5, 300, 2, 4⟩, ⟨4, 3, 400, 0, 5⟩, ⟨6, 3, 600, 11, 5⟩]
private def host := step (.host 14 pairs) one (resume 4)

#guard host.owner == .host 14 [⟨3, 5, 300, 2, 4⟩]
#guard host.resumes.map (fun r => (r.pair.flow, r.tick, r.armed)) ==
  [(2, 14, true), (4, 15, false), (6, 11, true)]
#guard host.children ==
  [⟨⟨10, 2, 7, 16⟩, 7, .txReady, 101, false⟩,
   ⟨⟨14, 1, 7, 17⟩, 7, .pacingTimer, 200, false⟩,
   ⟨⟨11, 1, 7, 18⟩, 7, .pacingTimer, 600, false⟩]
#guard host.port.cursor == 19
#guard (step (.host 14 pairs) port (resume 1)).resumes.isEmpty
#guard (step (.host 14 pairs) { one with busy := some 9 } (resume 4)).children.length == 2
#guard (step .switch { one with cursor := maxWord } (resume 4)).failure == some .origin
#guard (step .switch { one with cursor := maxWord - 1 } (resume 4)).failure == none
#guard (step .switch { one with cursor := maxWord } (pause 4)).failure == none
#guard (step (.host maxWord pairs) one { resume 4 with now := maxWord - 1 }).failure
  == some (.tick 2)
