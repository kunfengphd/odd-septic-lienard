import TaylorStatic
namespace Rotor.Cert.Taylor.Static
open Fast

set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem certify_eq : certify = Fast.certify := by
  funext m n
  rfl

end Rotor.Cert.Taylor.Static
