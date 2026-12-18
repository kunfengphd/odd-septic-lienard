import CertWindow
import CertBlock10

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem event_smallB_22 : Fast.refined s_smallB_22 r_smallB_22 = true := by decide +kernel
theorem event_smallB_23 : Fast.refined s_smallB_23 r_smallB_23 = true := by decide +kernel
theorem event_smallB_24 : Fast.refined s_smallB_24 r_smallB_24 = true := by decide +kernel
theorem event_smallB_25 : Fast.refined s_smallB_25 r_smallB_25 = true := by decide +kernel
end Rotor.Cert.Log
