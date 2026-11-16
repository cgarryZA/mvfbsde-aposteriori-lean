/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import LevyStochCalc.Brownian.Multidim
import LevyStochCalc.Brownian.MultidimIto
import LevyStochCalc.Brownian.AugmentedFiltration
import MVFBSDEContinuous.Setting
import MVFBSDEContinuous.Filtration.Blumenthal
import MVFBSDEContinuous.Ito
import MVFBSDEContinuous.Equation
import MVFBSDEContinuous.Error
import MVFBSDEContinuous.DeepBSDE
import MVFBSDEContinuous.PaperSpec.Section4
import MVFBSDEContinuous.Acceptance.Section4Refutations
import MVFBSDEContinuous.Acceptance.Section4Witnesses
import MVFBSDEContinuous.Acceptance.Section4TimeError
import MVFBSDEContinuous.Acceptance.Section4Estimates
import MVFBSDEContinuous.Acceptance.Section4DeepBSDE
import MVFBSDEContinuous.Acceptance.Section4Remark41
import MVFBSDEContinuous.Acceptance.Section4Dependence
import MVFBSDEContinuous.PaperSpec.AppendixA3
import MVFBSDEContinuous.Acceptance.AppendixA3
import MVFBSDEContinuous.PaperSpec.Section5
import MVFBSDEContinuous.Acceptance.Section5
import MVFBSDEContinuous.Acceptance.Section5Rate
import MVFBSDEContinuous.Examples5.LQEuler
import MVFBSDEContinuous.Acceptance.Section5RateBounded
import MVFBSDEContinuous.PaperSpec.Section5Output
import MVFBSDEContinuous.Acceptance.Section5RateOutput
import MVFBSDEContinuous.Examples5.LQRelative
import MVFBSDEContinuous.Acceptance.Section5Relative
import MVFBSDEContinuous.Acceptance.Section5Solutions
import MVFBSDEContinuous.Acceptance.Section5Converse
import MVFBSDEContinuous.Acceptance.Section5Poles
import MVFBSDEContinuous.Examples5.LQStrong
import MVFBSDEContinuous.Acceptance.Section5Strong
import MVFBSDEContinuous.Examples.FutureBrownian
import MVFBSDEContinuous.Examples.LevelSign
import MVFBSDEContinuous.Examples.HiddenGrowth
import MVFBSDEContinuous.Examples.ClipGrowth
import MVFBSDEContinuous.Acceptance.PrintedRefutations
import MVFBSDEContinuous.Acceptance.LemmaA2Printed
import MVFBSDEContinuous.Acceptance.Section4Printed
import MVFBSDEContinuous.Acceptance.Section4PrintedLoss
import MVFBSDEContinuous.Examples.SignDriver
import MVFBSDEContinuous.Acceptance.PrintedRefutationsLiteral
import MVFBSDEContinuous.Bridges.LiteralBrownian
import MVFBSDEContinuous.Acceptance.LiteralCorrectionWitnesses
import MVFBSDEContinuous.Acceptance.PrintedRefutationsSingle
import MVFBSDEContinuous.Acceptance.UniquenessSingle
import MVFBSDEContinuous.Acceptance.UniquenessSingleSetting
import MVFBSDEContinuous.Bridges.SquareIntegrability
import MVFBSDEContinuous.Bridges.BrownianExtension
import MVFBSDEContinuous.Bridges.ProgressiveVersion
import MVFBSDEContinuous.Bridges.ProgressiveTransfer
import MVFBSDEContinuous.Bridges.ProgressiveSolution
import MVFBSDEContinuous.Bridges.ProgressiveClosure
import MVFBSDEContinuous.Bridges.ProgressiveSigma
import MVFBSDEContinuous.Bridges.LawMeasurability
import MVFBSDEContinuous.Bridges.WassersteinBorel
import MVFBSDEContinuous.Examples.ProgressiveTerminal
import MVFBSDEContinuous.Horizon.Setting
import MVFBSDEContinuous.Horizon.Pullback
import MVFBSDEContinuous.Horizon.Transfer
import MVFBSDEContinuous.Horizon.Solution
import MVFBSDEContinuous.Horizon.ItoTransfer
import MVFBSDEContinuous.Horizon.Quantities
import MVFBSDEContinuous.PaperSpec.Section4Horizon
import MVFBSDEContinuous.Acceptance.Section4Horizon
import MVFBSDEContinuous.PaperSpec.Section4HorizonRemark
import MVFBSDEContinuous.Acceptance.Section4HorizonRemark
import MVFBSDEContinuous.Acceptance.Section4HorizonWitnesses
import MVFBSDEContinuous.Acceptance.PrintedGaps
import MVFBSDEContinuous.Acceptance.PrintedGapsPositive
import MVFBSDEContinuous.Acceptance.PrintedGapsGeneral
import MVFBSDEContinuous.Acceptance.PrintedRefutationsInherited
import MVFBSDEContinuous.Bridges.IntegrabilityReading
import MVFBSDEContinuous.Bridges.IntegrabilityWitnesses
import MVFBSDEContinuous.Examples.DetectorDrive
import MVFBSDEContinuous.Examples.GatedGrowth
import MVFBSDEContinuous.Acceptance.Proposition41Printed
import MVFBSDEContinuous.Examples.DriftClip
import MVFBSDEContinuous.Acceptance.LemmaA3Printed
import MVFBSDEContinuous.PaperSpec.AppendixA3Literal
import MVFBSDEContinuous.Acceptance.LemmaA3Literal

/-!
# Continuous time: Section 4 and Appendix A.2

The root of the library for the continuous-time part of the paper: the Brownian setting, the
continuous McKean–Vlasov FBSDE (1.1), Assumption (H.2), the errors `ERR`, `ERR_π` and the path
regularity `R_π`, and the results of Section 4. It is kept apart from `MVFBSDE`, the discrete
part, so that the discrete part builds with Mathlib alone. Brownian motion, its augmented
filtration and the Itô integral come from LevyStochCalc.
-/
