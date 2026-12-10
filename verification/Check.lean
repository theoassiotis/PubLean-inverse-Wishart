import NativeTheorem
import NativeClassification

open InverseWishart

example : Draft.Theorem1_6 := NativeReuseCheck.theorem1_6
example : Draft.OVClassification := NativeReuseCheck.ovClassification
example : Draft.OVErgodicApproximation := NativeReuseCheck.ovErgodicApproximation

#print axioms InverseWishart.NativeReuseCheck.theorem1_6
#print axioms InverseWishart.NativeReuseCheck.ovClassification
#print axioms InverseWishart.NativeReuseCheck.spectralMixingRecovery_weak
