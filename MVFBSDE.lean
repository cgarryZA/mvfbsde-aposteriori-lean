/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/
import MVFBSDE.Basic
import MVFBSDE.Wasserstein
import MVFBSDE.Setting
import MVFBSDE.Generator
import MVFBSDE.ConstantBounds
import MVFBSDE.SolutionSpace
import MVFBSDE.Scheme
import MVFBSDE.Estimator
import MVFBSDE.CondExp
import MVFBSDE.Moments
import MVFBSDE.Efficiency
import MVFBSDE.Stability
import MVFBSDE.AprioriBound
import MVFBSDE.AprioriTheorem
import MVFBSDE.OrthDecomp
import MVFBSDE.RiccatiMatrix
import MVFBSDE.LinearScheme
import MVFBSDE.Continuation
import MVFBSDE.StabilityTools
import MVFBSDE.StabilityAlgebra
import MVFBSDE.StabilitySetting
import MVFBSDE.StabilityForward
import MVFBSDE.StabilityBackward
import MVFBSDE.StabilityApriori
import MVFBSDE.StabilityEstimate
import MVFBSDE.StabilityTheorem
import MVFBSDE.Acceptance.AppendixA
import MVFBSDE.Examples.Coin
import MVFBSDE.Examples.LinearGenerator
import MVFBSDE.Examples.Solutions
import MVFBSDE.Examples.OneCoin
import MVFBSDE.Examples.FutureCoin
import MVFBSDE.Examples.DriftSource
import MVFBSDE.Examples.TwoCoins
import MVFBSDE.Examples.TwoCoin
import MVFBSDE.Examples.FutureDrift
import MVFBSDE.Examples.GrowthGenerator
import MVFBSDE.Examples.FiniteCoin
import MVFBSDE.Examples.FutureGrowth
import MVFBSDE.Acceptance.Section3
import MVFBSDE.Acceptance.Introduction
import MVFBSDE.Acceptance.IntroductionClaims
import MVFBSDE.Acceptance.Section2
import MVFBSDE.Acceptance.Remark21
import MVFBSDE.Acceptance.Section2Refutations
import MVFBSDE.Acceptance.Section2Continuation
import MVFBSDE.Acceptance.Section2Stability
import MVFBSDE.Acceptance.Section2WellPosedness
import MVFBSDE.Reliability
import MVFBSDE.ReliabilityConstants
import MVFBSDE.Acceptance.Section3Reliability
import MVFBSDE.LiteralSpace
import MVFBSDE.Bridges.GridMartingale
import MVFBSDE.Bridges.Driver
import MVFBSDE.Partition
import MVFBSDE.PartitionEfficiency
import MVFBSDE.PartitionLambda
import MVFBSDE.PartitionStep
import MVFBSDE.PartitionStabilitySetting
import MVFBSDE.PartitionStabilityForward
import MVFBSDE.PartitionStabilityBackward
import MVFBSDE.PartitionStabilityApriori
import MVFBSDE.PartitionStabilityEstimate
import MVFBSDE.PartitionStabilityTheorem
import MVFBSDE.PartitionReliability
import MVFBSDE.Examples.PartitionCoin
import MVFBSDE.PaperSpec.NonUniform
import MVFBSDE.Acceptance.NonUniform
import MVFBSDE.PaperSpec.PrintedGaps
import MVFBSDE.PaperSpec.Section2Single
import MVFBSDE.PaperSpec.Section2Inherited
import MVFBSDE.PaperSpec.Section2Justified
import MVFBSDE.PaperSpec.Section2Original
import MVFBSDE.PaperSpec.Section3Setting
import MVFBSDE.PaperSpec.Section2Contraction
import MVFBSDE.Acceptance.LiteralCorrections

/-!
# A posteriori error estimates for fully coupled McKean–Vlasov FBSDEs

The root of the library for the paper of Reisinger, Stockinger and Zhang, *A posteriori error
estimates for fully coupled McKean–Vlasov forward-backward SDEs*, IMA J. Numer. Anal. 44 (2024),
2323–2369 (arXiv:2007.07731).

The modules `Basic` to `Estimator` define the discrete setting of Sections 2 and 3: the
spaces, the grid and the driving martingale, the generator and Assumption (H.1), the solution
space, the scheme (2.1), the family (2.3) and the estimator (3.1). `MVFBSDE.PaperSpec` holds the
statements, one closed proposition for each clause of a claim of the paper; `MVFBSDE.Acceptance`
holds a theorem for each proposition that is proved, with that proposition as its type.
`MVFBSDE.Examples` holds a concrete filtered probability space with a driving martingale and a
generator satisfying (H.1), for witnesses and counterexamples.
-/
