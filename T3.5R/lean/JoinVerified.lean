import CertFull
import JoinComplete

/-! Final arithmetic discharge. This module is checked after every
reference flight has been reduced by the Lean kernel. -/
namespace Rotor.Join
theorem verified : Mechanical := Registry.mechanical Cert.full_records
end Rotor.Join

#print axioms Rotor.Cert.full_records
#print axioms Rotor.Join.verified
