import CertWindow
import CertBlock01

namespace Rotor.Cert.Log
set_option maxRecDepth 80000
set_option maxHeartbeats 50000000
theorem event_outerA_01 : Fast.refined s_outerA_01 r_outerA_01 = true := by decide +kernel
theorem event_lowerA_01 : Fast.refined s_lowerA_01 r_lowerA_01 = true := by decide +kernel
theorem event_lowerA_02 : Fast.refined s_lowerA_02 r_lowerA_02 = true := by decide +kernel
theorem event_lowerA_03 : Fast.refined s_lowerA_03 r_lowerA_03 = true := by decide +kernel
theorem event_lowerA_04 : Fast.refined s_lowerA_04 r_lowerA_04 = true := by decide +kernel
theorem event_lowerA_05 : Fast.refined s_lowerA_05 r_lowerA_05 = true := by decide +kernel
theorem event_lowerA_06 : Fast.refined s_lowerA_06 r_lowerA_06 = true := by decide +kernel
theorem event_lowerA_07 : Fast.refined s_lowerA_07 r_lowerA_07 = true := by decide +kernel
end Rotor.Cert.Log
