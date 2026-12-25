import Proof.Pfc.Control

open PfcControl DaysExecutor

private def pause (node : Nat) : Frame := ⟨7, 10, node, 6, 42, ⟨13, 3, true⟩⟩
private def resume (node : Nat) : Frame := { pause node with header := ⟨13, 3, false⟩ }

private def port : Port :=
  { mask := ({} : LeanGuard.Days.Semantics.Pfc.PauseMask).insert 3 [1, 4] |>.insert 5 [2]
    waiting := [⟨100, 5⟩, ⟨101, 3⟩, ⟨102, 3⟩]
    busy := none, ready := false, cursor := 16 }

private def one := (step port (resume 1)).port
private def free := step one (resume 4)

#guard (step port (pause 1)).record.after == [1, 4]
#guard (step port (pause 3)).record.after == [1, 3, 4]
#guard (step port (pause 3)).children.isEmpty
#guard (step port (resume 9)).record.after == [1, 4]
#guard (step { port with mask := ∅ } (resume 1)).record.after == []
#guard (step { port with mask := ∅ } (resume 1)).children.isEmpty
#guard (step port (resume 1)).children == []
#guard free.children == [⟨⟨10, 2, 7, 16⟩, 7, .txReady, 101, false⟩]
#guard free.port.ready && free.port.cursor == 17
#guard (step { free.port with ready := false } (resume 4)).children == []
#guard (step { one with busy := some 10 } (resume 4)).children == []
#guard (step { one with ready := true } (resume 4)).children == []
#guard (step { one with waiting := [⟨100, 5⟩] } (resume 4)).children == []

-- The frame takes effect also if the origin has no number left for the event.
#guard !(step { one with cursor := maxWord } (resume 4)).fits
#guard (step { one with cursor := maxWord - 1 } (resume 4)).fits
#guard (step { one with cursor := maxWord } (pause 4)).fits
