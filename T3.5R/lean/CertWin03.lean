import CertWindow
import CertBlock03

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem event_smallA_01 : Fast.refined s_smallA_01 r_smallA_01 = true := by decide +kernel
theorem event_smallA_02 : Fast.refined s_smallA_02 r_smallA_02 = true := by decide +kernel
theorem event_smallA_03 : Fast.refined s_smallA_03 r_smallA_03 = true := by decide +kernel
theorem event_smallA_04 : Fast.refined s_smallA_04 r_smallA_04 = true := by decide +kernel
theorem event_smallA_05 : Fast.refined s_smallA_05 r_smallA_05 = true := by decide +kernel
theorem event_smallA_06 : Fast.refined s_smallA_06 r_smallA_06 = true := by decide +kernel
theorem event_smallA_07 : Fast.refined s_smallA_07 r_smallA_07 = true := by decide +kernel
theorem event_smallA_08 : Fast.refined s_smallA_08 r_smallA_08 = true := by decide +kernel
end Rotor.Cert.Log
