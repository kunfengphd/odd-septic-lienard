import JoinRows

/-! All entries are matched to the published integer comparison chains
using only kernel arithmetic. No decimal read-back of a table is assumed. -/
namespace Rotor.Join
open Trap Cert Chains

def listed (f : Summary → Bool) := Log.records.any fun a => f a.1
def upRow (m : Model) (q : Arc) := listed (upCode m q.src q.hi)
def downRow (q : Arc) := listed (downCode q.src q.hi)
def outside (m : Model) := listed fun s => upCode m 220000000 220000000 s && fastCode 1250 s
def inner := listed fun s => upCode .smallA 175800000 175800000 s && fastCode 1105 s
def outer := listed fun s => downCode (-188000000) (-188000000) s && slowCode 1190 s

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
theorem anchors :
    outside .outerA = true ∧ outside .smallB = true ∧ inner = true ∧ outer = true := by
  decide +kernel
theorem smallA_rows : smallA40.steps.all (upRow .smallA) = true := by decide +kernel
theorem smallB_rows : smallB40.steps.all (upRow .smallB) = true := by decide +kernel
theorem lower_rows : lowerA40.steps.all downRow = true ∧ downRow lowerA40.hold = true := by
  decide +kernel

end Rotor.Join
