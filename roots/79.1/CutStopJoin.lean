import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import IGBlueprint.Lib.N79_1RayWindow
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N79_1RefTail
import IGBlueprint.Lib.N79_1DriverGlue
import IGBlueprint.Lib.N79_1RefCurve
import IGBlueprint.Lib.N79_1RayTransport
import IGBlueprint.Lib.N79_1ForceWord
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5Germ
import IGBlueprint.Lib.N79_1GapMoves
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.N23_1FinMono
import IGBlueprint.Lib.N23_1FinExclude
import IGBlueprint.Lib.N30_1FinKoebeReflect
import IGBlueprint.Lib.N29_6FinBack
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N26_1GeometricRead
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.RingGrowthGrow
import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz
import QuantumZipper.Proofs.Complex.JSArea
import InteractingSLE.Spec.Sobolev.CondMean
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import IGBlueprint.Lib.N30_1FinKoebeBoundaryFull
import Mathlib
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N24_5RayCore
import IGBlueprint.Lib.N27_1CapTrap
import IGBlueprint.Lib.N27_1MapBack
import IGBlueprint.Lib.N74_1Bdry
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Lib.N74_1Jordan
import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N8_2ArcTwist
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N8_2ArcCharts
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N27_4_MapArc
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N79_1Falls
import IGBlueprint.Lib.N79_1Retrace
import IGBlueprint.Lib.Stm30_1
import IGBlueprint.Lib.N29_1SideCross
import IGBlueprint.Lib.N29_1ChartOrientation
import IGBlueprint.Lib.N29_1Capacity
import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N25_2Harm
import IGBlueprint.Lib.N28_2FinAC
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N8_1FinMart
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N5_2FinU
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N3_2Free
import IGBlueprint.Lib.N3_2ChartUnique
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N9_8U
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Walk
import IGBlueprint.Lib.N15_1Early
import IGBlueprint.Lib.N6_4FinStage
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N42_1FinMList
import IGBlueprint.Lib.StrongMarkovConcat
import IGBlueprint.S42Continuation
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N14_1OpeningMatch
import IGBlueprint.Lib.N4_5ZH
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N61_1G
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N8_1FinWords
import IGBlueprint.Lib.ExtWangWuLevelFlank
import IGBlueprint.Outward
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1LiftAgreement
import IGBlueprint.Lib.N6_4FinCouple
import IGBlueprint.Lib.N4_5ZA
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_1GapLift
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N8_1FinTop
import IGBlueprint.Lib.N8_1FinAlign
import IGBlueprint.Lib.N8_1FinIso
import IGBlueprint.Lib.N8_1FinTv
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N8_1FinVal
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N8_1FinLim
import IGBlueprint.Lib.StrongMarkovLive
import IGBlueprint.Lib.N4_5PointMean
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Updates
import IGBlueprint.Lib.N29_5FinOrient
import IGBlueprint.Lib.N23_1RadialCover
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N3_2Select
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N4_6LiftCode
import IGBlueprint.Lib.N4_6FieldCode
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.S08Data
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N8_1FinHit
import IGBlueprint.Lib.N5_2FinM
import IGBlueprint.Lib.N14_1Avoid
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N8_3FinEnd
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N4_4
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N42_1FinCore
import IGBlueprint.Lib.N4_6Gen
import IGBlueprint.Lib.N4_6InverseTime
import IGBlueprint.Lib.N7_2FinDens
import IGBlueprint.Lib.N42_1FinSampler
import IGBlueprint.Lib.N7_3FinRegion
import IGBlueprint.Lib.N7_3FinEnd
import IGBlueprint.Lib.N4_1DiffMean
import IGBlueprint.Lib.N4_5MeanObserveCorrect
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N5_3FinField
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N37_3Active
import IGBlueprint.Lib.N7_3FinGiven
import IGBlueprint.S27CommonData
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N27_3FinRule
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.Stm27_1
import IGBlueprint.Lib.N21_2FinTime
import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N22_1FinLift
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.Stm28_3
import IGBlueprint.Lib.N29_1ContactBase
import IGBlueprint.S23
import IGBlueprint.Lib.N28_4FinAlign
import IGBlueprint.Lib.N28_3ReplicaFamily
import IGBlueprint.Lib.N28_3EqualAngleOrder
import IGBlueprint.Lib.N28_3RankAssembly
import IGBlueprint.Lib.N28_3Rank
import IGBlueprint.S21Entrance
import IGBlueprint.S24Window
import IGBlueprint.S24Order
import IGBlueprint.Lib.N26_3FinPlaneRec
import IGBlueprint.S26Inverse
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N30_1FinSelf
import IGBlueprint.Lib.N30_1FinKoebeDefs
import IGBlueprint.Lib.N30_1SurveyGeometry
import IGBlueprint.Lib.N30_1SurveyLevels
import IGBlueprint.Lib.N30_1PhysicalClock
import IGBlueprint.S29LiftsData
import IGBlueprint.Lib.N29_1CanonicalSublinear
import IGBlueprint.Lib.N29_1RestartFresh
import IGBlueprint.Lib.N29_1Contact
import IGBlueprint.Lib.N29_1FreshRule
import IGBlueprint.S28ReturnsData
import IGBlueprint.Lib.N27_1FinUni
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.N25_6FinDisk
import IGBlueprint.Lib.N28_3OpeningPairing
import IGBlueprint.Lib.N22_1FinPlane
import IGBlueprint.Lib.N25_1FinBank
import IGBlueprint.Lib.N24_3FinTopo
import IGBlueprint.Lib.N22_1FinMean
import IGBlueprint.Lib.N24_1FinPlane
import IGBlueprint.Lib.N30_2FinReflect
import IGBlueprint.Lib.N25_6FinGsn
import IGBlueprint.Lib.PlaneAlignment
import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinExit
import IGBlueprint.Lib.N23_1FinStop
import IGBlueprint.Lib.N25_6FinGsl
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N29_6Fin
import IGBlueprint.Lib.N28_1FinPolar
import IGBlueprint.Lib.N27_3FinRec
import IGBlueprint.Lib.N27_3FinMeas
import IGBlueprint.Lib.N28_2FinMove
import IGBlueprint.Lib.N27_1FinTps
import IGBlueprint.Lib.N25_6FinNest
import IGBlueprint.Lib.N27_3FinTip
import IGBlueprint.Lib.N4_1Final
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N2_4
import IGBlueprint.Lib.N27_1FinPair
import IGBlueprint.Lib.N27_1FinRegion
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.S05
import IGBlueprint.Lib.N27_1FinMatch
import IGBlueprint.Lib.N29_2OpeningChoice
import IGBlueprint.Lib.N24_1FinWord
import IGBlueprint.Lib.N23_1TargetWindow
import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N27_1FinComp
import IGBlueprint.Lib.N27_1FinAbs
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.N31_4
import IGBlueprint.Lib.N4_5O
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N27_3FinRefl
import IGBlueprint.Lib.N27_3FinBkB
import IGBlueprint.Lib.N27_3FinTipP
import IGBlueprint.Lib.N27_5FinCross
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N42_1FinFib
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N42_1FinFibLaw
import IGBlueprint.Lib.N42_1FinPart
import IGBlueprint.Lib.N42_1FinMMap
import IGBlueprint.Lib.N37_3Gm
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N42_1FinCode
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N37_3Kern0
import IGBlueprint.Lib.N42_1FinTower
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N37_3CapPath
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N6_3FinLines
import IGBlueprint.Lib.ExtWangWuLevelTriple
import IGBlueprint.Lib.N27_4FinEarly
import IGBlueprint.Lib.N27_4FinLaw
import IGBlueprint.Lib.N27_4FinExists
import IGBlueprint.Lib.N27_3FinComp
import IGBlueprint.Lib.N28_2FinRuleB
import IGBlueprint.Lib.N28_2FinHelp
import IGBlueprint.S27ArrivalData
import IGBlueprint.Lib.N28_2FinDom
import IGBlueprint.Lib.N26_1FinMain
import IGBlueprint.Lib.N27_3FinSide
import IGBlueprint.Lib.N27_3K1Pull
import IGBlueprint.Lib.N27_1FinMy
import IGBlueprint.Lib.N26_1FinRecover
import IGBlueprint.Lib.N25_1FinFam
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N30_2RecordedMean
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N59_2FinTip
import IGBlueprint.Lib.N27_3FinNest
import IGBlueprint.Lib.N27_3FinField
import IGBlueprint.Lib.N27_3FinTipL
import IGBlueprint.Lib.N27_3FinLaunch
import IGBlueprint.Lib.N27_1FinSeg
import IGBlueprint.Lib.N6_4FinFollow
import IGBlueprint.Lib.N6_4FinCleft
import IGBlueprint.Lib.N6_4FinJoin
import IGBlueprint.Lib.N3_2Subcurve
import IGBlueprint.Boundary
import IGBlueprint.Lib.N6_3FinReach
import IGBlueprint.Lib.N3_2Code
import IGBlueprint.Lib.N5_3FinSecant
import IGBlueprint.Lib.N15_7FinProb
import IGBlueprint.Lib.N5_2FinT
import IGBlueprint.Lib.N4_6RandomEdge
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Lib.N15_5FinJoin
import IGBlueprint.Arms
import IGBlueprint.Lib.DefectA03Arc
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N15_8FinTarget
import IGBlueprint.Lib.N8_3FinReal
import IGBlueprint.Lib.N8_3FinRet
import IGBlueprint.Lib.N8_3FinAgree
import IGBlueprint.Lib.N8_3FinEvt
import IGBlueprint.Lib.N8_3FinSub
import IGBlueprint.Lib.N8_3FinPair
import IGBlueprint.Lib.N15_3Mirror
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N14_1Cum
import IGBlueprint.Lib.N15_8FinWord
import IGBlueprint.Lib.N15_8FinLawGraph
import IGBlueprint.Lib.N15_5FinSwap
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N30_1Arc
import IGBlueprint.S04Path
import IGBlueprint.Lib.N6_3Keep
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N25_1FinDisc
import IGBlueprint.S25Germ
import IGBlueprint.Lib.N30_2Ker
import IGBlueprint.Lib.N30_2FinBank
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N27_1FinPot
import IGBlueprint.S25Bank
import IGBlueprint.Lib.N11_1FinNor
import IGBlueprint.Lib.N27_3K2Gen
import IGBlueprint.Lib.N4_6
import IGBlueprint.S04Local
import IGBlueprint.Lib.N27_4FinValid
import IGBlueprint.Lib.N27_4FinPock
import IGBlueprint.Lib.N27_4FinKit
import IGBlueprint.Lib.N6_3Arg
import IGBlueprint.Lib.N6_6Compose
import IGBlueprint.Lib.N27_4FinLand
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N27_4FinFirst
import IGBlueprint.Lib.N27_4FinRecover
import IGBlueprint.Lib.N4_1ChainJordan
import IGBlueprint.Lib.N4_6LaunchGeometry
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N29_6FinTip
import IGBlueprint.Lib.N27_5FinTerm
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N27_3K8Same
import IGBlueprint.Lib.N27_3K8Det
import IGBlueprint.Lib.N29_2Reindex
import IGBlueprint.Lib.N28_1FinGood
import IGBlueprint.Lib.N4_1Refl
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N5_3LiftTransport
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N29_8Lens
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.PlaneFieldChart
import IGBlueprint.Lib.N43_1FinRep
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N43_1FinBrc
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N24_3Fin
import IGBlueprint.Lib.N43_1FinFam
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N26_4Fin
import IGBlueprint.Lib.Stm27_3
import IGBlueprint.Lib.N27_5FinLoc
import IGBlueprint.Lib.N27_3K8Ref
import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N5_2FinI
import IGBlueprint.Lib.N37_3MC
import IGBlueprint.Lib.N4_6ClosedHit
import IGBlueprint.Lib.N4_1ImageStop
import IGBlueprint.Lib.N29_6FinBank
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.N4_1BVReflect
import IGBlueprint.Lib.N4_6LaunchLift
import IGBlueprint.Lib.N27_5FinLRRead
import IGBlueprint.Lib.N28_2P2Con
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N28_2P5Mob
import IGBlueprint.Lib.N27_1FinCapB
import IGBlueprint.Lib.N27_1FinCapC
import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.ExtYuLeft
import IGBlueprint.Lib.N27_4FinRider
import IGBlueprint.Lib.N4_6RestartFamily
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N43_1FinRepM
import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.ExtBeffaraIndep
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_4FinNest
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N5_3Fin
import IGBlueprint.Lib.N28_2FinTrackB
import IGBlueprint.Lib.N24_3FinMean
import IGBlueprint.Lib.N28_1FinClean
import IGBlueprint.Lib.N28_2P4Dir
import IGBlueprint.S28Loops
import IGBlueprint.Lib.Stm29_2
import IGBlueprint.RegularStarts
import IGBlueprint.Lib.N29_12FinFollow
import IGBlueprint.Lib.N29_12FinSec
import IGBlueprint.Lib.N27_1FinBkC
import IGBlueprint.Lib.N27_1FinBkA
import IGBlueprint.Lib.N29_7FinChart
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_1Q5
import IGBlueprint.Lib.N29_8FinMean
import IGBlueprint.Lib.N27_1Q14Law
import IGBlueprint.Lib.N25_1FinCut
import IGBlueprint.Lib.N27_1Q3
import IGBlueprint.Lib.N27_1FinTail
import IGBlueprint.Lib.N27_1Q11Cut
import IGBlueprint.Lib.N27_1Q6Tip
import IGBlueprint.Lib.N27_5FinLRChart
import IGBlueprint.Lib.N27_1Q11Law
import IGBlueprint.Lib.N26_1FinBank
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N27_1FinIdxB
import IGBlueprint.Lib.N26_1FinShift
import IGBlueprint.Lib.N29_6FinStop
import IGBlueprint.Lib.N24_3FinVary
import IGBlueprint.Lib.GivenOutput
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Meetings
import IGBlueprint.Lib.N27_1Q5Log
import IGBlueprint.Lib.N26_2
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N27_1Q13Arg
import IGBlueprint.Lib.N27_1FinBcA
import IGBlueprint.Lib.N27_1Q10Ac
import IGBlueprint.Lib.N27_5FinLR
import IGBlueprint.Lib.N29_7FinUp
import IGBlueprint.Lib.N26_1FinRead
import IGBlueprint.Lib.N29_7FinLevy
import IGBlueprint.Lib.N25_1FinBridge
import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N27_1Q1
import IGBlueprint.Lib.N27_1Q10All
import IGBlueprint.Lib.N27_1Q10Hist
import IGBlueprint.Lib.N27_1Q10Tr
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N27_3K7GArc
import IGBlueprint.Lib.N23_1Fin
import IGBlueprint.Lib.N27_5RpmCore
import IGBlueprint.Lib.N27_5FinLRImg
import IGBlueprint.Lib.N27_1Q9
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N28_2P5Side
import IGBlueprint.Lib.N28_2P5Ext
import IGBlueprint.Lib.N29_5FinUnif
import IGBlueprint.Lib.N30_2FinCell
import IGBlueprint.Lib.N28_2P5Arcs
import IGBlueprint.Lib.N28_2FinTrackC
import IGBlueprint.Lib.N28_2FinLocal
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.N28_2P10Hit
import IGBlueprint.Lib.N28_2P10Zero
import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.N29_1ShareAssembly
import IGBlueprint.Lib.N29_1Sampling
import IGBlueprint.S28GraphData
import IGBlueprint.Lib.N28_3RestartAlignment
import IGBlueprint.Lib.Stm28_4
import IGBlueprint.S27Arrival
import IGBlueprint.Lib.N29_1ClosedTranslate
import IGBlueprint.Lib.N29_1DirectedStationarity
import IGBlueprint.Lib.N29_1RationalTransfer
import IGBlueprint.Lib.N29_1StationaryDeckOrder
import IGBlueprint.Lib.N29_2CanonicalPair
import IGBlueprint.Lib.N29_2CanonicalSandwich
import IGBlueprint.Lib.N29_1X
import IGBlueprint.Lib.N29_1BankEquality
import IGBlueprint.Lib.N29_2RelativeCovariance
import IGBlueprint.Lib.N29_2Assembly
import IGBlueprint.Lib.N28_1Fin
import IGBlueprint.Lib.N29_8PropCross
import IGBlueprint.Lib.N29_7FinDense
import IGBlueprint.Lib.N29_7FinGreen
import IGBlueprint.Lib.N42_1FinGauss
import IGBlueprint.Lib.N24_3FinPush
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N73_1FinMix
import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N29_5Fin
import IGBlueprint.Lib.N30_1RecordedFlattening
import IGBlueprint.Lib.N30_1ClockSwitch
import IGBlueprint.Lib.N28_4FinLeast
import IGBlueprint.Lib.N30_1FinKoebeDecay
import IGBlueprint.Lib.N30_1FinKoebeSetup
import IGBlueprint.Lib.N30_1FinKoebeLength
import IGBlueprint.Lib.N30_1FinKoebeLimit
import IGBlueprint.Lib.N30_1FinKoebeCharts
import IGBlueprint.Lib.N30_1FinKoebeFaces
import IGBlueprint.Candidates
import IGBlueprint.Lib.N33_1RepDefs
import IGBlueprint.Lib.N16_1FinRet
import IGBlueprint.Lib.N15_1Components
import IGBlueprint.S15Shore
import IGBlueprint.Lib.N15_8FinRegion
import IGBlueprint.Lib.N15_6Q
import IGBlueprint.Lib.N14_2Mark
import IGBlueprint.Lib.N15_5FinContact
import IGBlueprint.Lib.N17_1FinTriv
import IGBlueprint.Lib.N5_2FinQ
import IGBlueprint.Lib.ExtWangWuLevelKoe
import IGBlueprint.Lib.ExtWangWuLevelReach
import IGBlueprint.Lib.ExtWangWuLevelArc
import IGBlueprint.Lib.N14_2Null
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N8_3FinGlue
import IGBlueprint.Lib.N15_7Fin
import IGBlueprint.Lib.N6_5FinShare
import IGBlueprint.Lib.N3_2Conjugate
import IGBlueprint.Lib.N15_8FinContract
import IGBlueprint.Lib.N15_5Closed
import IGBlueprint.Lib.N15_6S
import IGBlueprint.Lib.N15_7FinChamber
import IGBlueprint.Lib.N6_4FinSpec
import IGBlueprint.Lib.N6_4FinPull
import IGBlueprint.Lib.N15_5FinRay
import IGBlueprint.Lib.N16_1FinJoint
import IGBlueprint.Lib.N16_1FinClock
import IGBlueprint.Lib.N6_3FinTrans
import IGBlueprint.Lib.StrongMarkovVisit
import IGBlueprint.Lib.N15_4FinTail
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Derivatives
import IGBlueprint.Lib.N19_4Add
import IGBlueprint.Lib.WeakReflect
import IGBlueprint.Bands
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N6_5FinSide
import IGBlueprint.Lib.N9_4FinLoop
import IGBlueprint.Lib.N9_4FinWk
import IGBlueprint.Lib.N17_1FinTrav
import IGBlueprint.Lib.N15_1Relative
import IGBlueprint.Lib.N17_1FinMix
import IGBlueprint.S17CutData
import IGBlueprint.HalfRays
import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.Stm43_3
import IGBlueprint.S43MatchingData
import IGBlueprint.S31NetsData
import IGBlueprint.SurveyKernels
import IGBlueprint.Lib.Stm30_4
import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N30_2FinAsm
import IGBlueprint.Lib.N30_2FinRepl
import IGBlueprint.Lib.N30_2FinArc
import IGBlueprint.Lib.N30_1SurveyUnion
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N30_2FinNear
import IGBlueprint.Lib.N30_2FinWindow
import IGBlueprint.Lib.N30_2FinOne
import IGBlueprint.Lib.N30_2SplitConditional
import IGBlueprint.S26Reflection
import IGBlueprint.Lib.N30_2PairRecovery
import IGBlueprint.Lib.N30_2ProperGermRecovery
import IGBlueprint.Lib.N42_1FinRead
import IGBlueprint.Lib.N30_2FinDefs
import IGBlueprint.Lib.N30_2Rec
import IGBlueprint.Lib.N26_1FinLabel
import IGBlueprint.Lib.N26_1FinPas
import IGBlueprint.Lib.N27_1Q1Hist
import IGBlueprint.Lib.N25_1FinReplay
import IGBlueprint.Lib.N26_3FinStop
import IGBlueprint.Lib.N30_2Cpl
import IGBlueprint.Lib.N22_1FinRelift
import IGBlueprint.Lib.N22_1FinGround
import IGBlueprint.Lib.N30_2FinB2Res
import IGBlueprint.Lib.N22_1FinBound
import IGBlueprint.Lib.N25_1FinAsm
import IGBlueprint.Lib.N30_2ComponentTest
import IGBlueprint.Lib.N30_2FinD
import IGBlueprint.Lib.N25_1FinPos
import IGBlueprint.Lib.N30_2FinFPlane
import IGBlueprint.Lib.N25_1FinZero
import IGBlueprint.Lib.N30_2FinC1Var
import IGBlueprint.Lib.N26_2X
import IGBlueprint.Lib.N26_2E
import IGBlueprint.Lib.N30_2FinC1Reg
import IGBlueprint.Lib.N30_4FinMix
import IGBlueprint.Capacities
import IGBlueprint.Lib.N30_3FinCI
import IGBlueprint.Lib.N25_1FinPin
import IGBlueprint.Lib.N25_1FinCutK
import IGBlueprint.Lib.N25_1FinPlaneIso
import IGBlueprint.Lib.N25_3FinFwdA
import IGBlueprint.Lib.N26_1FinTiltB
import IGBlueprint.Lib.N22_1KernShift
import IGBlueprint.Lib.N30_2EnergyTestFamily
import IGBlueprint.S30MarkedData
import IGBlueprint.Capacity
import IGBlueprint.Lib.N30_4FinCap
import IGBlueprint.Lib.N30_4FinEneLim
import IGBlueprint.Lib.N30_4FinBanCh
import IGBlueprint.Lib.Stm30_3
import IGBlueprint.S30LatticeData
import IGBlueprint.Lib.N30_2AnnulusCircle
import IGBlueprint.Lib.N39_1
import IGBlueprint.Lib.N25_1FinRec
import IGBlueprint.Lib.N30_3FinLiLevy
import IGBlueprint.Lib.N30_4FinCurDefs
import IGBlueprint.Lib.N30_4FinCurChr
import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N30_4FinRing
import IGBlueprint.Lib.N25_1FinGreen
import IGBlueprint.Lib.N25_3FinAdm
import IGBlueprint.Lib.N27_3K8Loc
import IGBlueprint.Lib.N30_4FinCutRep
import IGBlueprint.Lib.N30_4FinOwRa
import IGBlueprint.Lib.N24_3FinBlum
import IGBlueprint.Lib.N30_4FinOwSDefs
import IGBlueprint.Lib.N30_4FinCurDec
import IGBlueprint.TipGraphs
import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N28_3BankMean
import IGBlueprint.Lib.N30_5FinMkDefs
import IGBlueprint.Lib.N30_5FinDefs
import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N30_5FinMkMesh
import IGBlueprint.Lib.N30_5FinMkCov
import IGBlueprint.Lib.N25_5BankTests
import IGBlueprint.Lib.N25_5Fin
import IGBlueprint.Lib.N30_4FinSMeB
import IGBlueprint.Lib.N30_4FinSMeK
import IGBlueprint.Lib.N30_1PastRadial
import IGBlueprint.Lib.N25_1FinRays
import IGBlueprint.Lib.N5_3FinRecon
import IGBlueprint.Lib.N6_4FinWords
import IGBlueprint.Lib.BankTest
import IGBlueprint.Lib.N14_1Pocket
import IGBlueprint.Lib.N24_1FinLaw
import IGBlueprint.Lib.Stm30_5
import IGBlueprint.Lib.N30_5FinMkAdd
import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N29_8PlaneGreen
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N4_5ZF
import IGBlueprint.Lib.N17_2Glue
import IGBlueprint.Lib.N4_1BVCluster
import IGBlueprint.Lib.N4_6PostPhys
import IGBlueprint.Lib.N10_6FinSeg
import IGBlueprint.Lib.N10_6FinRst
import IGBlueprint.Lib.N6_3Past
import IGBlueprint.Lib.N6_3Fix
import IGBlueprint.Lib.N8_2FinFar
import IGBlueprint.Lib.N8_2FinGerm
import IGBlueprint.Lib.N8_2FinOsc
import IGBlueprint.Lib.StrongMarkovStage
import IGBlueprint.Lib.N8_2FinDrv
import IGBlueprint.Lib.N1_1Runs
import IGBlueprint.Lib.N5_4Transfer
import IGBlueprint.Lib.N74_1Sep
import IGBlueprint.Lib.N8_2FinEnt
import IGBlueprint.Lib.N8_2FinInf
import IGBlueprint.Lib.N8_2FinRay
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N5_4FinLand
import IGBlueprint.Lib.N5_2FinR
import IGBlueprint.Lib.N15_1Back
import IGBlueprint.Lib.ChordLaunchSeparation
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.S10CrossData
import IGBlueprint.Lib.N61_1K
import IGBlueprint.Lib.ExtYuFlip
import IGBlueprint.Lib.N6_5FinRev
import IGBlueprint.Lib.N9_4FinMix
import IGBlueprint.Lib.N7_2FinProf
import IGBlueprint.Lib.N7_2FinTurn
import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N6_3Stub
import IGBlueprint.Lib.N7_2FinEnds
import IGBlueprint.Lib.N6_5FinGerm
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N14_1Det
import IGBlueprint.Lib.N14_1RecordRead
import IGBlueprint.Lib.N9_1Closed
import IGBlueprint.Lib.N9_4FinTlt2
import IGBlueprint.Lib.N10_6FinState
import IGBlueprint.S09Data
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N8_4FinLow
import IGBlueprint.Lib.N4_5U
import IGBlueprint.Lib.N7_2Fin
import IGBlueprint.Lib.N3_2Closed
import IGBlueprint.Lib.N3_2Product
import IGBlueprint.Lib.N3_2Decode
import IGBlueprint.Lib.N7_1Final
import IGBlueprint.Lib.N6_5FinTilt
import IGBlueprint.Story
import IGBlueprint.RadialMarkov
import IGBlueprint.Lib.N23_1CoverTip
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N36_3NullAnalytic
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N27_1DiskCongr
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.GrownDriver
import IGBlueprint.Lib.GrownLift
import IGBlueprint.Lib.GrownRigid
import IGBlueprint.Lib.GrownRing
import IGBlueprint.Lib.GrownTip
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N27_3FinCode
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N79_GrownArms
import IGBlueprint.Lib.RingGrowthAll
import IGBlueprint.Lib.N20_0View
import IGBlueprint.Lib.N20_0Generated
import IGBlueprint.Lib.N20_0TraceRead
import IGBlueprint.Lib.N20_0WindowCover
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N74_1Scale
import IGBlueprint.Lib.HydroTrack
import IGBlueprint.Lib.RadSewB
import IGBlueprint.Lib.N20_2Acc
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import IGBlueprint.Geometry
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1EdgeLog
import IGBlueprint.Lib.N30_2Trace

section Part_S4clean
section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### w2: `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs.1] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

/-! ## Block Q: the lines in the strip (igx-s4). Paper: board2/s4/q-lines.md -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines

/-- the level `x` of the strip -/
def level (x : ℝ) : Set Sph := pt '' {z : ℂ | z.re = x}

/-- a line of path `s`, stopped at its first visit of the level `x` -/
def StoppedLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (x : ℝ) (A : Curve) :=
  I.lineBefore p h s A ∧ A.finish ∈ level x ∧ A.firstTime (level x) = 1

/-- **The line is a piece of a generated plane ray which continues the stub** (general, 07:59Z). It speaks of the curve
alone. -/
def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- the part of the window left of the level `x'` -/
def collar (I : AnnularCut) (x' : ℝ) : Window := win (pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}))

/-- a point of the strip over the physical point `z` -/
def stripPoint (I : AnnularCut) (z : ℂ) : ℂ :=
  Classical.epsilon fun w : ℂ => w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z

/-! The reference disk is the EXTERIOR chart of the stub (not the annular chart): there the radial driver of the
reference continues the driver of the stub's ray. -/

/-- the driver is the height at which the ray's own driver reads the tip (board2/lead/Q-TIP.md) -/
def ReadsTip (I : AnnularCut) (e : PlaneRay) : Prop :=
  Tendsto (fun w => value (e.j I.time (I.logPoint w))) (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I))
    (𝓝 (cis (e.w I.time)))

/-- the clause `marked` gets in Joint6; a named hypothesis until then -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- a ray of which the stub is a prefix and which reads the tip at `driver` -/
def refRay (I : AnnularCut) : PlaneRay :=
  Classical.epsilon fun e : PlaneRay => e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

/-- from the strip to the exterior disk of the stub -/
def stubMap (I : AnnularCut) (w : ℂ) : ℂ := value ((refRay I).j I.time (I.logPoint w))

/-- continuous argument of `stubMap`, equal to the driver's angle at the tip -/
def refArg (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun a : ℂ → ℝ => ContinuousOn a I.openStrip ∧ (∀ w ∈ I.openStrip, ArgOf (a w) (stubMap I w)) ∧
    Tendsto a (𝓝[I.openStrip] ((I.driver : ℂ) * Complex.I)) (𝓝 ((refRay I).w I.time))

/-- continuous argument of its derivative, `π` more than `refArg` on the inner edge -/
def refTurn (I : AnnularCut) : ℂ → ℝ :=
  Classical.epsilon fun b : ℂ → ℝ => Lift I.openStrip (stubMap I) b ∧
    Tendsto (fun w => b w - refArg I w) (𝓝[I.openStrip] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π)

/-- the angle of the force point in the exterior disk -/
def refForce (I : AnnularCut) : ℝ := limUnder (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)) (refArg I)

/-- the word of the radial reference: the tip and the force point of the cut, read in the exterior disk -/
def refWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ

/-- the physical point read in the exterior disk -/
def diskPoint (I : AnnularCut) (z : ℂ) : ℂ := stubMap I (stripPoint I z)

/-- what the change from the disk to the physical coordinate adds to the regular field: the insertion at `0` of the
disk field, the turning of the chart, and the two terms of `physicalMean` -/
def diskShift (p : PairParameters) (I : AnnularCut) (z : ℂ) : ℝ :=
  (refWord p I).strength p.q * refArg I (stripPoint I z) - chi p.q * refTurn I (stripPoint I z) +
    AnnularCut.γ p * (I.diskLift (stripPoint I z)).im + chi p.q * I.diskTurn (stripPoint I z)

/-- the regular disk field of the radial reference -/
def refLaw (p : PairParameters) (I : AnnularCut) : Measure DiskField :=
  gffLaw dWin ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2))

/-- the disk field read on the collar of the window -/
def toCollar (p : PairParameters) (I : AnnularCut) (x' : ℝ) (h : DiskField) : Fld (collar I x') :=
  pullAdd (collar I x') (diskPoint I) (diskShift p I) h

/-! ### Pieces -/

/-! ### w2: the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) ∧
      (Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
        InnerProductSpace.HarmonicOnNhd (refTurn I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refTurn I (w + (2 * π : ℝ) * Complex.I) = refTurn I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (fun w => refTurn I w - refArg I w)
          (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 π)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, hb⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  obtain ⟨hbex, hbu⟩ := hb ((I.driver + I.force) / 2)
  have hbsp : Lift (strip I.modulus) (stubMap I) (refTurn I) ∧
      Tendsto (fun w => refTurn I w - refArg I w)
        (𝓝[strip I.modulus] ((((I.driver + I.force) / 2 : ℝ) : ℂ) * Complex.I)) (𝓝 π) :=
    Classical.epsilon_spec hbex
  obtain ⟨hbh, hbp, hbl⟩ := hbu (refTurn I) hbsp.1 hbsp.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩,
    hbsp.1, hbh, hbp, hbl⟩

/-- The inner edge read in the exterior chart, in the words of s4. -/
theorem ref_edge (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      ∀ y : ℝ, Tendsto (refArg I) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (α y)) := by
  obtain ⟨α, hc, ha, hp, hd, -, hF, ⟨-, -, -, -, hal⟩, -⟩ := ref_data hI ht
  exact ⟨α, hc, ha, hp, hd, hF, hal⟩

/-- The words of s4. -/
theorem ref_read (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) I.openStrip ∧ (∀ w ∈ I.openStrip, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ I.openStrip, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ I.openStrip, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ I.openStrip, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      ContinuousOn (refArg I) I.openStrip ∧ ∀ w ∈ I.openStrip, ArgOf (refArg I w) (stubMap I w) := by
  obtain ⟨h1, -, h2, h3, h4, h5, h6, h7, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨h8, h9, -⟩, -⟩ := ref_data hI ht
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- The order of the force point behind the tip. -/
theorem ref_force_mem {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0 ∧
      (I.separated → refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) := by
  obtain ⟨α, -, hαa, hαp, hαd, hF, -⟩ := ref_data hI ht
  have h : I.force - I.driver ∈ Icc 0 (2 * π) := hI.2.2.2.2.2.2.1
  rw [hF, ← hαd]
  constructor
  · have h1 := hαa.antitone (show I.driver ≤ I.force by linarith [h.1])
    have h2 := hαa.antitone (show I.force ≤ I.driver + 2 * π by linarith [h.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩
  · intro hs
    have hs' : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h1 := hαa (show I.driver < I.force by linarith [hs'.1])
    have h2 := hαa (show I.force < I.driver + 2 * π by linarith [hs'.2])
    rw [hαp] at h2
    exact ⟨by linarith, by linarith⟩

/-- The logarithm of the disk coordinate of a marked cut and its turning. -/
theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs.1
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs.1
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]

/-! ### w2: E4 -/

theorem collar_periodic {m : ℝ} {u : ℂ → ℝ}
    (h1 : ∀ w ∈ strip m, u (w + (2 * π : ℝ) * Complex.I) = u w) :
    ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := by
  intro j w hw
  have hmemj (k : ℤ) : w + (k * (2 * π) : ℝ) * Complex.I ∈ strip m := by
    simpa [strip] using hw
  have hstep (k : ℤ) : u (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
      u (w + (k * (2 * π) : ℝ) * Complex.I) := by
    have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
        (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
    rw [e1, h1 _ (hmemj k)]
  induction j using Int.induction_on with
  | zero => simp
  | succ k ih => rw [hstep k, ih]
  | pred k ih =>
    have h := hstep (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

theorem collar_ref_harmonic (p : PairParameters) (I : AnnularCut) :
    InnerProductSpace.HarmonicOnNhd
      ((refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2)) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have harg (a : ℝ) : InnerProductSpace.HarmonicAt (fun z : ℂ => (1 - z * cis (-a)).arg) z := by
    have hn : ‖cis (-a)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hs : 1 - z * cis (-a) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have h := (Complex.re_le_norm (z * cis (-a))).trans_lt
        (by rwa [norm_mul, hn, mul_one] : ‖z * cis (-a)‖ < 1)
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have han : AnalyticAt ℂ (fun z : ℂ => Complex.log (1 - z * cis (-a))) z :=
      (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).clog hs
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 han.harmonicAt_im
    exact Filter.Eventually.of_forall fun y => Complex.log_im _
  have hc (c : ℝ) : InnerProductSpace.HarmonicAt (fun _ : ℂ => c) z :=
    (analyticAt_const (v := (c : ℂ))).harmonicAt_re
  set C : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2 with hC
  set w := refWord p I with hw
  have h := ((hc (C - (w.w + (∑ i, w.ρ i * w.v i) / 2) / Real.sqrt p.q)).sub
    ((harg w.w).const_smul (c := 2 / Real.sqrt p.q))).sub
    ((harg (refForce I)).const_smul (c := p.ρ / Real.sqrt p.q))
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  refine Filter.Eventually.of_forall fun y => ?_
  have e1 : ∑ i : w.Idx, w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - y * cis (-refForce I)).arg := by
    exact Fin.sum_univ_one (fun i => w.ρ i / Real.sqrt p.q * (1 - y * cis (-w.v i)).arg)
  simp only [CircleWord.harmonic, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e1]

theorem collar_ref_eq (p : PairParameters) (I : AnnularCut) (C : ℝ) (z : ℂ) :
    (refWord p I).harmonic p.q C z =
      C - ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
        p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
  have h1 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i * (refWord p I).v i = p.ρ * refForce I :=
    Fin.sum_univ_one _
  have h2 : ∑ i : (refWord p I).Idx, (refWord p I).ρ i / Real.sqrt p.q *
      (1 - z * cis (-(refWord p I).v i)).arg =
      p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1, h2]
  rfl

theorem collar_arg_one_sub_cis {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 2 * π) :
    (1 - cis θ).arg = (θ - π) / 2 := by
  have hs : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have e : 1 - cis θ = (2 * Real.sin (θ / 2) : ℝ) *
      (Complex.cos (((θ - π) / 2 : ℝ) : ℂ) + Complex.sin (((θ - π) / 2 : ℝ) : ℂ) * Complex.I) := by
    have hc : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hsn : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
    have h2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at h
      linarith
    have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hsn]
    unfold cis
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h2, h3]
    push_cast
    ring
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-- The reference mean at the point of the circle which the strip point `y·i` goes to. -/
theorem collar_edge_value (p : PairParameters) (I : AnnularCut) (hp : p.good) {β : ℝ}
    (h1 : (refRay I).w I.time - 2 * π < β) (h2 : β < (refRay I).w I.time)
    (hf : refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0) (hβ : β ≠ refForce I) :
    (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) (cis β) =
      π * chi p.q / 2 - AnnularCut.γ p * β +
        (if refForce I < β then -lam p.q else lam p.q - p.r) := by
  set a := (refRay I).w I.time with ha
  set v := refForce I with hv
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hcis (x c : ℝ) : cis x * cis (-c) = cis (x - c) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hturn (x : ℝ) : cis (x + 2 * π) = cis x := by
    unfold cis
    rw [show (((x + 2 * π : ℝ)) : ℂ) * Complex.I = (x : ℂ) * Complex.I + 2 * π * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hA : (1 - cis β * cis (-a)).arg = (β - a + π) / 2 := by
    rw [hcis, ← hturn (β - a), collar_arg_one_sub_cis (by linarith) (by linarith)]
    ring
  have hγ : AnnularCut.γ p = (p.ρ + 2) / (2 * Real.sqrt p.q) := by
    unfold AnnularCut.γ fullTurn PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  have hr : p.r = lam p.q * (p.ρ + 2) := by
    have h : lam p.q ≠ 0 := by
      unfold lam InteractingSLE.sleLambda; exact (div_pos Real.pi_pos hq).ne'
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    field_simp
    ring
  rw [collar_ref_eq, ← ha, ← hv, hA, hcis]
  split_ifs with h
  · have hB : (1 - cis (β - v)).arg = (β - v - π) / 2 := by
      rw [collar_arg_one_sub_cis (by linarith) (by linarith [hf.1])]
    rw [hB, hγ]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring
  · have h' : β < v := lt_of_le_of_ne (not_lt.1 h) hβ
    have hB : (1 - cis (β - v)).arg = (β - v + π) / 2 := by
      rw [← hturn (β - v), collar_arg_one_sub_cis (by linarith [hf.2]) (by linarith)]
      ring
    rw [hB, hγ, hr]
    unfold lam InteractingSLE.sleLambda
    field_simp
    ring

/-- A periodic function of the strip which tends to zero at the left edge does so uniformly. -/
theorem collar_uniform {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hper : ∀ (j : ℤ) (w : ℂ), w ∈ strip m → u (w + (j * (2 * π) : ℝ) * Complex.I) = u w)
    (hlim : ∀ y : ℝ, Tendsto u (𝓝[strip m] ((y : ℂ) * Complex.I)) (𝓝 0)) :
    ∀ ε > 0, ∃ δ > 0, ∀ w ∈ strip m, w.re < δ → |u w| < ε := by
  intro ε hε
  by_contra h
  push Not at h
  have h' : ∀ n : ℕ, ∃ w ∈ strip m, w.im ∈ Icc 0 (2 * π) ∧ w.re < 1 / (n + 1) ∧ ε ≤ |u w| := by
    intro n
    obtain ⟨w, hw, hwr, hwu⟩ := h (1 / (n + 1)) (by positivity)
    set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
    have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
      simp [hj]; ring
    refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_, hre ▸ hwr, (hper j w hw).symm ▸ hwu⟩
    · show (w + (j * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 m
      rw [hre]; exact hw
    · have h1 := Int.floor_le (w.im / (2 * π))
      have h2 := Int.lt_floor_add_one (w.im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      rw [him]
      exact ⟨by linarith, by linarith⟩
  choose w hws hwi hwr hwu using h'
  have hK : IsCompact ((Icc 0 m) ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
  have hmem : ∀ n, w n ∈ (Icc 0 m) ×ℂ (Icc 0 (2 * π)) := fun n =>
    ⟨Ioo_subset_Icc_self (hws n), hwi n⟩
  obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hmem
  have hare : a.re = 0 := by
    have h1 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 a.re) :=
      (Complex.continuous_re.tendsto a).comp ha
    have h2 : Tendsto (fun n => (w (φ n)).re) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (hws (φ n)).1.le) (fun n => (hwr (φ n)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have haI : a = (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hare]
  have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip m] ((a.im : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.2 ⟨haI ▸ ha, Eventually.of_forall fun n => hws (φ n)⟩
  have h2 := ((hlim a.im).comp h1).abs
  rw [abs_zero] at h2
  have h3 := ge_of_tendsto' h2 fun n => hwu (φ n)
  linarith

/-- Zero horizontal limits at all but countably many heights give a two dimensional limit at every height. -/
theorem collar_zero {m : ℝ} (hm : 0 < m) {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (strip m)) {y0 r M : ℝ} (hr : 0 < r) (hrm : r ≤ m)
    (hM : ∀ w ∈ strip m, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ M) {E : Set ℝ} (hE : E.Countable)
    (hlim : ∀ y ∉ E, Tendsto (fun x : ℝ => u (x + y * Complex.I)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto u (𝓝[strip m] ((y0 : ℂ) * Complex.I)) (𝓝 0) := by
  set a : ℂ := (y0 : ℂ) * Complex.I with ha
  set v : ℂ → ℝ := fun w => u (a + w) with hv
  have hmem (w : ℂ) (h0 : 0 < w.re) (hw : ‖w‖ < r) : a + w ∈ strip m := by
    have h1 : (a + w).re = w.re := by simp [ha]
    show (a + w).re ∈ Ioo 0 m
    rw [h1]
    exact ⟨h0, (Complex.re_le_norm w).trans_lt (hw.trans_le hrm)⟩
  have hvh : InnerProductSpace.HarmonicOnNhd v {w | 0 < w.re ∧ ‖w‖ < r} := fun w hw => by
    have hsopen : IsOpen (strip m) :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := m)).preimage Complex.continuous_re
    exact harmonicAt_comp_of_analyticAt hsopen hu (analyticAt_const.add analyticAt_id)
      (hmem w hw.1 hw.2)
  have hvM : ∀ w : ℂ, 0 < w.re → ‖w‖ < r → |v w| ≤ M := fun w h0 hw =>
    hM _ (hmem w h0 hw) (by rwa [add_sub_cancel_left])
  have hE' : ((fun y => y + y0) ⁻¹' E).Countable := hE.preimage (add_left_injective y0)
  have h := tendsto_zero_of_horizontal hr hvh hvM hE' fun y hy _ => by
    refine (hlim (y + y0) hy).congr fun x => ?_
    show u _ = u (a + (x + y * Complex.I))
    congr 1
    rw [ha]; push_cast; ring
  have hsub : Tendsto (fun w => w - a) (𝓝[strip m] a) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun w : ℂ => w - a) (𝓝 a) (𝓝 (a - a)) :=
        (continuous_id.sub continuous_const).tendsto a
      rw [sub_self] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : (w - a).re = w.re := by simp [ha]
      show 0 < (w - a).re
      rw [h1]; exact hw.1
  refine (h.comp hsub).congr fun w => ?_
  show u (a + (w - a)) = u w
  rw [add_sub_cancel]

/-- E4: on a collar of the inner edge the annular field is absolutely continuous with respect to the disk field of
the reference (Markov property and Cameron-Martin; the two means agree on the inner edge). -/
theorem collar_equivalent (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    IsProbabilityMeasure (I.gaussian p) ∧ collar I x' ≤ I.window ∧
      (I.gaussian p).map (restrictField (collar I x')) ≪ (refLaw p I).map (toCollar p I x') := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set L := logMap I.modulus I.map with hL
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hspre : IsPreconnected (strip I.modulus) :=
    ((convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reLm).isPreconnected
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (L w) := by
    rw [hLpt w hw]; rfl
  -- open sets of the strip have open images
  have hopen : ∀ s ⊆ strip I.modulus, IsOpen s → IsOpen (L '' s) := by
    have han : AnalyticOnNhd ℂ L (strip I.modulus) := hLd.analyticOnNhd hsopen
    rcases han.is_constant_or_isOpen hspre with ⟨c, hc⟩ | h
    · exfalso
      have hw1 : ((I.modulus / 2 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      have hw2 : ((I.modulus / 4 : ℝ) : ℂ) ∈ strip I.modulus := by
        show (((I.modulus / 4 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
        rw [Complex.ofReal_re]; exact ⟨by linarith, by linarith⟩
      obtain ⟨j, hj⟩ := hLinj _ hw1 _ hw2 ((hc _ hw1).trans (hc _ hw2).symm)
      have h := congrArg Complex.re hj
      simp at h
      linarith
    · exact h
  -- the window is the image of the strip
  have hpts : points I.window = L '' strip I.modulus := by
    show interior (pt ⁻¹' I.region) = _
    rw [hLim, hreg]
    exact ((hO.inter hf.1.1.2.1.1).preimage OnePoint.continuous_coe).interior_eq
  have hcol : points (collar I x') = L '' {w | w.re ∈ Ioo 0 x'} := by
    have hsub : {w : ℂ | w.re ∈ Ioo 0 x'} ⊆ strip I.modulus := fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
    have e : pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'}) = L '' {w | w.re ∈ Ioo 0 x'} := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        refine ⟨w, hw, OnePoint.coe_injective ?_⟩
        show pt (L w) = pt z
        rw [← hlog w (hsub hw), hwz]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w, hw, hlog w (hsub hw)⟩
    show interior (pt ⁻¹' (I.logPoint '' {w : ℂ | w.re ∈ Ioo 0 x'})) = _
    rw [e]
    exact (hopen _ hsub ((isOpen_Ioo (a := (0 : ℝ)) (b := x')).preimage
      Complex.continuous_re)).interior_eq
  have hVA : collar I x' ≤ I.window := by
    show points (collar I x') ⊆ points I.window
    rw [hcol, hpts]
    exact image_mono fun w hw => ⟨hw.1, hw.2.trans hx.2⟩
  -- the reference chart on the window
  obtain ⟨hr1, hr2, -, hr3, hr4, hr5, hr6, -, -⟩ := ref_read I hI ht
  have hstrip : I.openStrip = strip I.modulus := rfl
  rw [hstrip] at hr1 hr2 hr3 hr4 hr5 hr6
  obtain ⟨α, -, hαa, hαp, hαd, hFα, hFt, ⟨hac, -, hah, hap, haα⟩, hbl, hbh, hbp, hbπ⟩ := ref_data hI ht
  obtain ⟨⟨hζd, -, -⟩, hζp, hζh, hτl, -, hτh, hτp⟩ := cut_lift hI
  -- the stub map is periodic
  have hSj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      stubMap I (w + (j * (2 * π) : ℝ) * Complex.I) = stubMap I w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show value ((refRay I).j I.time (I.logPoint _)) = value ((refRay I).j I.time (I.logPoint _))
    rw [e]
  -- the point of the strip over a point of the window
  have hsp : ∀ w ∈ strip I.modulus, ∃ j : ℤ,
      stripPoint I (L w) = w + (j * (2 * π) : ℝ) * Complex.I := by
    intro w hw
    have hex : ∃ w' : ℂ, w'.re ∈ Ioo 0 I.modulus ∧ w'.im ∈ Ico 0 fullTurn ∧
        I.logPoint w' = pt (L w) := by
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hw, ?_, ?_⟩
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        have e1 : (w + (j * (2 * π) : ℝ) * Complex.I).im =
            w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
          simp [hj]; ring
        rw [e1]
        refine ⟨by linarith, ?_⟩
        show _ < 2 * π
        linarith
      · rw [← hlog w hw]
        unfold AnnularCut.logPoint
        have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
            (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
        rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h : (stripPoint I (L w)).re ∈ Ioo 0 I.modulus ∧ (stripPoint I (L w)).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I (L w)) = pt (L w) := Classical.epsilon_spec hex
    have h' : pt (L w) = pt (L (stripPoint I (L w))) := by
      rw [← hlog _ h.1]; exact h.2.2.symm
    exact hLinj w hw _ h.1 (OnePoint.coe_injective h')
  have hdp : ∀ w ∈ strip I.modulus, diskPoint I (L w) = stubMap I w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show stubMap I (stripPoint I (L w)) = stubMap I w
    rw [hj, hSj j w hw]
  have himg : diskPoint I '' points I.window = stubMap I '' strip I.modulus := by
    rw [hpts, image_image]
    exact image_congr hdp
  -- local inverses of the maps of the strip
  have hinv : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (strip I.modulus) →
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, g w = g w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) →
      ∀ w0 ∈ strip I.modulus, ∃ σ : ℂ → ℂ, AnalyticAt ℂ σ (g w0) ∧ σ (g w0) = w0 ∧
        ∀ᶠ z in 𝓝 (g w0), σ z ∈ strip I.modulus ∧ g (σ z) = z := by
    intro g hg hginj w0 hw0
    set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
    have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
    have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
    have hgd : DifferentiableOn ℂ g B := hg.mono inter_subset_left
    have hgi : InjOn g B := by
      intro a ha b hb hab
      obtain ⟨j, hj⟩ := hginj a ha.1 b hb.1 hab
      have hd : dist b a < 2 * π := by
        have h1 := Metric.mem_ball.1 ha.2
        have h2 := Metric.mem_ball'.1 hb.2
        have h3 := dist_triangle b w0 a
        rw [dist_comm w0 b] at h2
        rw [dist_comm a w0] at h1
        linarith
      have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
        have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
          rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
        rwa [e1] at hd
      have hj1 : |(j : ℝ)| < 1 := by
        have := Real.two_pi_pos
        nlinarith
      have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
      rw [hj, hj0]; simp
    set σ := Function.invFunOn g B with hσ
    have hσg : ∀ w ∈ B, σ (g w) = w := fun w hw => hgi.leftInvOn_invFunOn hw
    have hgσ : ∀ y ∈ g '' B, σ y ∈ B ∧ g (σ y) = y := fun y hy =>
      ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
    have himo : IsOpen (g '' B) :=
      (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ g hgd hgi).isOpen
    have hσd : DifferentiableOn ℂ σ (g '' B) := fun y hy =>
      (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hgd hgi hσg hy).differentiableAt
        |>.differentiableWithinAt
    have hz : g w0 ∈ g '' B := ⟨w0, hw0B, rfl⟩
    refine ⟨σ, hσd.analyticAt (himo.mem_nhds hz), hσg w0 hw0B, ?_⟩
    filter_upwards [himo.mem_nhds hz] with y hy
    exact ⟨(hgσ y hy).1.1, (hgσ y hy).2⟩
  -- the reference chart is conformal
  have hlper (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      L (w + (j * (2 * π) : ℝ) * Complex.I) = L w := by
    have e : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
      unfold AnnularCut.logPoint
      have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
          (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    refine OnePoint.coe_injective ?_
    show pt (L _) = pt (L w)
    rw [← hlog _ (hmemj j w hw), ← hlog w hw, e]
  have hfd : DifferentiableOn ℂ (diskPoint I) (points I.window) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : DifferentiableAt ℂ (fun z => stubMap I (σ z)) (L w0) := by
      have h0 : DifferentiableAt ℂ (stubMap I) (σ (L w0)) := by
        rw [hσ0]
        exact hr1.differentiableAt (hsopen.mem_nhds hw0)
      exact h0.comp (L w0) hσa.differentiableAt
    refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hσ] with z hz
    rw [← hdp _ hz.1, hz.2]
  have hfi : InjOn (diskPoint I) (points I.window) := by
    intro a ha b hb h
    rw [hpts] at ha hb
    obtain ⟨w, hw, rfl⟩ := ha
    obtain ⟨w', hw', rfl⟩ := hb
    rw [hdp w hw, hdp w' hw'] at h
    obtain ⟨j, hj⟩ := hr3 w hw w' hw' h
    rw [hj, hlper j w hw]
  have hfD : MapsTo (diskPoint I) (points I.window) (Metric.ball 0 1) := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hdp w hw, mem_ball_zero_iff]
    exact hr2 w hw
  have himgV : diskPoint I '' points (collar I x') = stubMap I '' {w | w.re ∈ Ioo 0 x'} := by
    rw [hcol, image_image]
    exact image_congr fun w hw => hdp w ⟨hw.1, hw.2.trans hx.2⟩
  have hne : (points (collar I x')).Nonempty := by
    rw [hcol]
    refine Set.Nonempty.image _ ⟨((x' / 2 : ℝ) : ℂ), ?_⟩
    show (((x' / 2 : ℝ) : ℂ)).re ∈ Ioo 0 x'
    rw [Complex.ofReal_re]; exact ⟨by linarith [hx.1], by linarith [hx.1]⟩
  have hclO : closure (diskPoint I '' points (collar I x')) ∩ Metric.ball 0 1 ⊆
      diskPoint I '' points I.window := by
    rintro ζ ⟨hζ, hζ1⟩
    rw [himg]
    rw [himgV, mem_closure_iff_seq_limit] at hζ
    obtain ⟨z, hz, hzl⟩ := hζ
    have h' : ∀ n, ∃ w : ℂ, w.re ∈ Ioo 0 x' ∧ w.im ∈ Icc 0 (2 * π) ∧ stubMap I w = z n := by
      intro n
      obtain ⟨w, hw, hwz⟩ := hz n
      set j : ℤ := -⌊w.im / (2 * π)⌋ with hj
      have hre : (w + (j * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
      have him : (w + (j * (2 * π) : ℝ) * Complex.I).im = w.im - ⌊w.im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      refine ⟨w + (j * (2 * π) : ℝ) * Complex.I, ?_, ?_,
        (hSj j w ⟨hw.1, hw.2.trans hx.2⟩).trans hwz⟩
      · rw [hre]; exact hw
      · have h1 := Int.floor_le (w.im / (2 * π))
        have h2 := Int.lt_floor_add_one (w.im / (2 * π))
        rw [le_div_iff₀ Real.two_pi_pos] at h1
        rw [div_lt_iff₀ Real.two_pi_pos] at h2
        rw [him]
        exact ⟨by linarith, by linarith⟩
    choose w hwr hwi hwz using h'
    have hK : IsCompact ((Icc 0 x') ×ℂ (Icc 0 (2 * π))) := isCompact_Icc.reProdIm isCompact_Icc
    have hmem : ∀ n, w n ∈ (Icc 0 x') ×ℂ (Icc 0 (2 * π)) := fun n =>
      ⟨Ioo_subset_Icc_self (hwr n), hwi n⟩
    obtain ⟨a, ha, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
    have hzφ : Tendsto (fun n => stubMap I (w (φ n))) atTop (𝓝 ζ) := by
      simp only [hwz]
      exact hzl.comp hφ.tendsto_atTop
    have hws : ∀ n, w (φ n) ∈ strip I.modulus := fun n => ⟨(hwr _).1, (hwr _).2.trans hx.2⟩
    rcases ha.1.1.eq_or_lt with h0 | h0
    · exfalso
      have haI : a = (a.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [← h0]
      have h1 : Tendsto (fun n => w (φ n)) atTop (𝓝[strip I.modulus] ((a.im : ℂ) * Complex.I)) :=
        tendsto_nhdsWithin_iff.2 ⟨haI ▸ hlim, Eventually.of_forall hws⟩
      have h2 : ‖ζ‖ = 1 := tendsto_nhds_unique hzφ.norm ((hr6 a.im).comp h1)
      have h3 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ1
      linarith
    · have has : a ∈ strip I.modulus := ⟨h0, ha.1.2.trans_lt hx.2⟩
      refine ⟨a, has, ?_⟩
      exact tendsto_nhds_unique
        ((hr1.continuousOn.continuousAt (hsopen.mem_nhds has)).tendsto.comp hlim) hzφ
  obtain ⟨r0, hr0, hann⟩ := hr4
  have hann' : ∀ z : ℂ, r0 < ‖z‖ → ‖z‖ < 1 → z ∈ diskPoint I '' points I.window := by
    intro z h1 h2
    rw [himg]
    exact hann z h1 h2
  -- the two means
  set M := (refWord p I).harmonic p.q (π * chi p.q / 2 - p.ρ * lam p.q / 2) with hMdef
  have hMh : InnerProductSpace.HarmonicOnNhd M (Metric.ball 0 1) := collar_ref_harmonic p I
  have hMc : ContinuousOn M (Metric.ball 0 1) := fun z hz =>
    (hMh z hz).1.continuousAt.continuousWithinAt
  have hMl : LocallyIntegrableOn M (points dWin) := by
    rw [IGBlueprint.Lib.N21_1Pair.points_diskWin]
    exact hMc.locallyIntegrableOn Metric.isOpen_ball.measurableSet
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
    have htot : (refWord p I).total = p.ρ := by
      change ∑ _i : Fin 1, p.ρ = p.ρ
      exact Fin.sum_univ_one _
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold CircleWord.strength AnnularCut.γ fullTurn
    rw [htot]
    congr 1
    unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  set u0 : ℂ → ℝ := fun w => I.regularMean p w - AnnularCut.γ p * w.im -
    (refWord p I).strength p.q * refArg I w + chi p.q * refTurn I w with hu0
  have hu0p : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u0 (w + (j * (2 * π) : ℝ) * Complex.I) = u0 w := by
    refine collar_periodic fun w hw => ?_
    have h1 : I.regularMean p (w + (2 * π : ℝ) * Complex.I) = I.regularMean p w := hu.2.1 w hw
    simp only [hu0]
    rw [h1, hap w hw, hbp w hw, hs']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    ring
  set u : ℂ → ℝ := fun w => u0 w - M (stubMap I w) with hudef
  have hup : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      u (w + (j * (2 * π) : ℝ) * Complex.I) = u w := fun j w hw => by
    simp only [hudef]
    rw [hu0p j w hw, hSj j w hw]
  have huh : InnerProductSpace.HarmonicOnNhd u (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h3 : InnerProductSpace.HarmonicAt (refArg I) w := hah w hw
    have h4 : InnerProductSpace.HarmonicAt (refTurn I) w := hbh w hw
    have h5 : InnerProductSpace.HarmonicAt (fun w => M (stubMap I w)) w :=
      harmonicAt_comp_of_analyticAt Metric.isOpen_ball hMh
        (hr1.analyticAt (hsopen.mem_nhds hw)) (mem_ball_zero_iff.2 (hr2 w hw))
    have h := (((h1.sub (h2.const_smul (c := AnnularCut.γ p))).sub
      (h3.const_smul (c := (refWord p I).strength p.q))).add
      (h4.const_smul (c := chi p.q))).sub h5
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hudef, hu0, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  set E : Set ℝ := range (fun j : ℤ => I.driver + fullTurn * j) ∪
    range (fun j : ℤ => I.force + fullTurn * j) with hE
  have hEc : E.Countable := (countable_range _).union (countable_range _)
  have hfm := (ref_force_mem hI ht).2 hs
  have hbank : ∀ y ∉ E, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y hy
    set n : ℤ := ⌊(y - I.driver) / (2 * π)⌋ with hn
    set t := y - n * (2 * π) with htd
    have hy' : ∀ j : ℤ, t ≠ I.driver + fullTurn * j ∧ t ≠ I.force + fullTurn * j := by
      intro j
      constructor
      · intro h
        refine hy (Or.inl ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
      · intro h
        refine hy (Or.inr ⟨j + n, ?_⟩)
        have e : fullTurn = 2 * π := rfl
        simp only [e] at h ⊢
        push_cast; linarith
    have h1 := Int.floor_le ((y - I.driver) / (2 * π))
    have h2 := Int.lt_floor_add_one ((y - I.driver) / (2 * π))
    rw [← hn, le_div_iff₀ Real.two_pi_pos] at h1
    rw [← hn, div_lt_iff₀ Real.two_pi_pos] at h2
    have htl : I.driver < t := by
      refine lt_of_le_of_ne (by linarith) fun h => (hy' 0).1 ?_
      simp [← h]
    have htr : t < I.driver + 2 * π := by linarith
    have htf : t ≠ I.force := fun h => (hy' 0).2 (by simp [h])
    have hsep : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have hfl : I.driver < I.force := by linarith [hsep.1]
    have hfr : I.force < I.driver + 2 * π := by linarith [hsep.2]
    have hβ1 : (refRay I).w I.time - 2 * π < α t := by
      rw [← hαd, ← hαp]; exact hαa htr
    have hβ2 : α t < (refRay I).w I.time := by
      rw [← hαd]; exact hαa htl
    have hβ3 : α t ≠ refForce I := by
      rw [hFα]; exact fun h => htf (hαa.injective h)
    have hval := collar_edge_value p I hp hβ1 hβ2 hfm hβ3
    rw [← hMdef] at hval
    have hMat : ContinuousAt M (cis (α t)) := by
      have hsl (c : ℝ) (h0 : α t - c ≠ 0) (hl : -(2 * π) < α t - c) (hr : α t - c < 2 * π) :
          ContinuousAt (fun z : ℂ => (1 - z * cis (-c)).arg) (cis (α t)) := by
        have e : cis (α t) * cis (-c) = cis (α t - c) := by
          unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hmem : 1 - cis (α t) * cis (-c) ∈ Complex.slitPlane := by
          refine Or.inl ?_
          have hc : Real.cos (α t - c) ≠ 1 := fun h =>
            h0 ((Real.cos_eq_one_iff_of_lt_of_lt hl hr).1 h)
          have hre : (cis (α t - c)).re = Real.cos (α t - c) := Complex.exp_ofReal_mul_I_re _
          rw [e, Complex.sub_re, Complex.one_re, hre, sub_pos]
          exact lt_of_le_of_ne (Real.cos_le_one _) hc
        exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hmem)
          (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
      have hA := hsl ((refRay I).w I.time) (sub_neg.2 hβ2).ne (by linarith)
        (by linarith [Real.two_pi_pos])
      have hB := hsl (refForce I) (sub_ne_zero.2 hβ3) (by linarith [hfm.2]) (by linarith [hfm.1])
      have e1 : M = fun z => (π * chi p.q / 2 - p.ρ * lam p.q / 2) -
          ((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q -
          2 / Real.sqrt p.q * (1 - z * cis (-(refRay I).w I.time)).arg -
          p.ρ / Real.sqrt p.q * (1 - z * cis (-refForce I)).arg := by
        funext z
        rw [hMdef]
        exact collar_ref_eq p I _ z
      rw [e1]
      exact (continuousAt_const.sub (continuousAt_const.mul hA)).sub (continuousAt_const.mul hB)
    have hR := AnnularCut.regularMean_bank p hI t hy'
    have hR' : Tendsto (I.regularMean p) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I))
        (𝓝 (AnnularCut.leftHeight p I t + AnnularCut.γ p * t)) := hR
    have him : Tendsto (fun w : ℂ => w.im) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 t) := by
      have h := (Complex.continuous_im.tendsto ((t : ℂ) * Complex.I)).mono_left
        (nhdsWithin_le_nhds (s := strip I.modulus))
      simpa using h
    have hA := haα t
    have hB : Tendsto (refTurn I) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 (π + α t)) :=
      ((hbπ t).add hA).congr fun w => sub_add_cancel _ _
    have hS := hMat.tendsto.comp (hFt t)
    have hsum := (((hR'.sub (him.const_mul (AnnularCut.γ p))).sub
      (hA.const_mul ((refWord p I).strength p.q))).add (hB.const_mul (chi p.q))).sub hS
    have hlh : AnnularCut.leftHeight p I t = -π * chi p.q / 2 +
        (if t < I.force then -lam p.q else lam p.q - p.r) := by
      have h0 : ⌊(t - I.driver) / fullTurn⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        show (t - I.driver) / (2 * π) ∈ Ico (0 : ℝ) 1
        exact ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
          (div_lt_one Real.two_pi_pos).2 (by linarith)⟩
      unfold AnnularCut.leftHeight
      simp only [h0, Int.cast_zero, mul_zero, sub_zero, zero_mul]
    have hiff : refForce I < α t ↔ t < I.force := by
      rw [hFα]; exact hαa.lt_iff_gt
    have hzero : AnnularCut.leftHeight p I t + AnnularCut.γ p * t - AnnularCut.γ p * t -
        (refWord p I).strength p.q * α t + chi p.q * (π + α t) - M (cis (α t)) = 0 := by
      rw [hval, hlh, hs']
      simp only [hiff]
      ring
    rw [hzero] at hsum
    have ht0 : Tendsto u (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) (𝓝 0) := hsum
    have hshift : Tendsto (fun w => w + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝[strip I.modulus] ((t : ℂ) * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun w : ℂ => w + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)
            (𝓝[strip I.modulus] ((y : ℂ) * Complex.I))
            (𝓝 ((y : ℂ) * Complex.I + (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I)) :=
          ((continuous_id.add (continuous_const
            (y := (((-n : ℤ) * (2 * π) : ℝ) : ℂ) * Complex.I))).tendsto
            ((y : ℂ) * Complex.I)).mono_left nhdsWithin_le_nhds
        have e : (y : ℂ) * Complex.I + ((-n : ℤ) * (2 * π) : ℝ) * Complex.I =
            (t : ℂ) * Complex.I := by
          rw [htd]; push_cast; ring
        rw [e] at h
        exact h
      · filter_upwards [self_mem_nhdsWithin] with w hw using hmemj _ w hw
    refine (ht0.comp hshift).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hup _ w hw
  have hall : ∀ y : ℝ, Tendsto u (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 0) := by
    intro y0
    obtain ⟨C, hC⟩ := AnnularCut.regularMean_bounded p hI
    obtain ⟨d1, hd1, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 (haα y0) 1 one_pos
    obtain ⟨d2, hd2, h2⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hbπ y0) 1 one_pos
    have hMb : ∀ z, |M z| ≤ |π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π := by
      intro z
      rw [hMdef, collar_ref_eq]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
        (add_le_add (abs_sub _ _) ?_)) ?_)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
    set r := min (min d1 d2) (min 1 I.modulus) with hr
    have hr0' : 0 < r := lt_min (lt_min hd1 hd2) (lt_min one_pos hm)
    have hrm : r ≤ I.modulus := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ strip I.modulus, ‖w - (y0 : ℂ) * Complex.I‖ < r → |u w| ≤ B := by
      refine ⟨C + |AnnularCut.γ p| * (|y0| + 1) +
        |(refWord p I).strength p.q| * (|α y0| + 1) + |chi p.q| * (|α y0| + 1 + (π + 1)) +
        (|π * chi p.q / 2 - p.ρ * lam p.q / 2| +
        |((refRay I).w I.time + p.ρ * refForce I / 2) / Real.sqrt p.q| +
        |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π), fun w hw hwr => ?_⟩
      have hd : dist w ((y0 : ℂ) * Complex.I) < r := by rwa [dist_eq_norm]
      have e1 := h1 hw (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have e2 := h2 hw (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [Real.dist_eq] at e1 e2
      have hA : |refArg I w| ≤ |α y0| + 1 := by
        have h := abs_sub_abs_le_abs_sub (refArg I w) (α y0)
        linarith
      have hT : |refTurn I w| ≤ |α y0| + 1 + (π + 1) := by
        have h := abs_sub_abs_le_abs_sub (refTurn I w - refArg I w) π
        rw [abs_of_pos Real.pi_pos] at h
        have h' := abs_add_le (refTurn I w - refArg I w) (refArg I w)
        rw [sub_add_cancel] at h'
        linarith
      have hI' : |w.im| ≤ |y0| + 1 := by
        have h := (Complex.abs_im_le_norm (w - (y0 : ℂ) * Complex.I)).trans hwr.le
        have h' : (w - (y0 : ℂ) * Complex.I).im = w.im - y0 := by simp
        rw [h'] at h
        have h'' := abs_sub_abs_le_abs_sub w.im y0
        have : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hR : |I.regularMean p w| ≤ C := hC w hw
      simp only [hudef, hu0]
      refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hR ?_)) ?_)) ?_))
        (hMb _))
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI' (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    refine collar_zero hm huh hr0' hrm hB hEc fun y hy => ?_
    refine (hbank y hy).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h : Tendsto (fun x : ℝ => (x : ℂ) + y * Complex.I) (𝓝 0)
          (𝓝 (((0 : ℝ) : ℂ) + y * Complex.I)) :=
        (Complex.continuous_ofReal.add continuous_const).tendsto 0
      rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I = y * Complex.I by simp] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hm] with x hx
      show ((x : ℂ) + y * Complex.I).re ∈ Ioo 0 I.modulus
      simpa using hx
  have huni := collar_uniform hm hup hall
  -- the mean in the disk
  set τ := Function.invFunOn (stubMap I) (strip I.modulus) with hτ
  set m : ℂ → ℝ := fun ζ => u0 (τ ζ) with hmdef
  have hmS : ∀ w ∈ strip I.modulus, m (stubMap I w) = u0 w := by
    intro w hw
    have hex : ∃ a ∈ strip I.modulus, stubMap I a = stubMap I w := ⟨w, hw, rfl⟩
    have h1 : τ (stubMap I w) ∈ strip I.modulus := Function.invFunOn_mem hex
    have h2 : stubMap I (τ (stubMap I w)) = stubMap I w := Function.invFunOn_eq hex
    obtain ⟨j, hj⟩ := hr3 w hw _ h1 h2.symm
    show u0 (τ (stubMap I w)) = u0 w
    rw [hj, hu0p j w hw]
  have hmM : ∀ w ∈ strip I.modulus, m (stubMap I w) - M (stubMap I w) = u w := fun w hw => by
    rw [hmS w hw]
  have hd : InnerProductSpace.HarmonicOnNhd (fun z => m z - M z) (diskPoint I '' points I.window) := by
    rw [himg]
    rintro ζ ⟨w0, hw0, rfl⟩
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv (stubMap I) hr1 hr3 w0 hw0
    have h := harmonicAt_comp_of_analyticAt hsopen huh hσa (by rw [hσ0]; exact hw0)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    filter_upwards [hσ] with z hz
    show u (σ z) = m z - M z
    rw [← hmM _ hz.1, hz.2]
  have hd0 : ∀ ζ : ℂ, ‖ζ‖ = 1 → Tendsto (fun z => m z - M z) (𝓝[Metric.ball 0 1] ζ) (𝓝 0) := by
    intro ζ hζ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := huni ε hε
    obtain ⟨r, hr1', hr'⟩ := hr5 δ hδ
    have hn : ∀ᶠ z in 𝓝[Metric.ball 0 1] ζ, max r r0 < ‖z‖ :=
      (continuous_norm.tendsto ζ).mono_left nhdsWithin_le_nhds
        |>.eventually (lt_mem_nhds (show max r r0 < ‖ζ‖ by rw [hζ]; exact max_lt hr1' hr0))
    filter_upwards [hn, self_mem_nhdsWithin] with z hz hz1
    obtain ⟨w, hw, rfl⟩ := hann z ((le_max_right _ _).trans_lt hz) (mem_ball_zero_iff.1 hz1)
    rw [hmM w hw, Real.dist_eq, sub_zero]
    refine h w hw (not_le.1 fun hle => ?_)
    have h1 := hr' w hw hle
    have h2 := (le_max_left r r0).trans_lt hz
    linarith
  have hmc : ContinuousOn m (diskPoint I '' points I.window) := by
    have h1 : ContinuousOn (fun z => m z - M z) (diskPoint I '' points I.window) := fun z hz =>
      (hd z hz).1.continuousAt.continuousWithinAt
    have h2 : ContinuousOn M (diskPoint I '' points I.window) := hMc.mono hfD.image_subset
    exact (h1.add h2).congr fun z _ => (sub_add_cancel _ _).symm
  -- the shift
  set F : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
    AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hFdef
  have hFp : ∀ (j : ℤ) (w : ℂ), w ∈ strip I.modulus →
      F (w + (j * (2 * π) : ℝ) * Complex.I) = F w := by
    refine collar_periodic fun w hw => ?_
    simp only [hFdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, hs']
    ring
  have hgF : ∀ w ∈ strip I.modulus, diskShift p I (L w) = F w := by
    intro w hw
    obtain ⟨j, hj⟩ := hsp w hw
    show F (stripPoint I (L w)) = F w
    rw [hj, hFp j w hw]
  have hgc : ContinuousOn (diskShift p I) (points I.window) := by
    have hFc : ContinuousOn F (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    intro z hz
    rw [hpts] at hz
    obtain ⟨w0, hw0, rfl⟩ := hz
    obtain ⟨σ, hσa, hσ0, hσ⟩ := hinv L hLd hLinj w0 hw0
    have h : ContinuousAt (fun z => F (σ z)) (L w0) := by
      refine ContinuousAt.comp (g := F) ?_ hσa.continuousAt
      rw [hσ0]
      exact hFc.continuousAt (hsopen.mem_nhds hw0)
    refine (h.congr ?_).continuousWithinAt
    filter_upwards [hσ] with z hz
    rw [← hgF _ hz.1, hz.2]
  have hmg : ∀ z ∈ points I.window, m (diskPoint I z) + diskShift p I z = I.physicalMean p z := by
    intro z hz
    rw [hpts] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨j, hj⟩ := hsp w hw
    have hw1 := hmemj j w hw
    have e : I.physicalMean p (L w) = I.regularMean p (stripPoint I (L w)) +
        AnnularCut.γ p * ((I.diskLift (stripPoint I (L w))).im - (stripPoint I (L w)).im) +
        chi p.q * I.diskTurn (stripPoint I (L w)) := rfl
    rw [hdp w hw, hmS w hw, hgF w hw, e, hj, ← hu0p j w hw, ← hFp j w hw]
    simp only [hu0, hFdef]
    ring
  obtain ⟨hprob, hac'⟩ := IGBlueprint.Lib.N79_2.collar_ac (A := I.window) (V := collar I x')
    (f := diskPoint I) (g := diskShift p I) (m := m) (M := M) (mphys := I.physicalMean p)
    hVA hne hfd hfi hfD hclO hr0 hann' hMl (hMc.mono hfD.image_subset) hmc hgc hmg hd hd0
  exact ⟨hprob, hVA, hac'⟩

/-! ### w2: the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.marked) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs.1
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)

/-! ### The first path in the reference, cut into pieces

E1, E3: the radial coupling of 21.1 gives, on the field of the collar, a curve which is a stopped line of every field
with that restriction, and which is driven (w2's `N79_1DriverGlue`: the driver of the stub up to `I.time`, then the
radial driver). -/

/-- the driver of the stub's ray up to `I.time`, then the radial driver of the reference -/
def glued (I : AnnularCut) (r : Radial) : ℝ → ℝ := fun t =>
  if t ≤ I.time then (refRay I).U t
  else (refRay I).U I.time - (r.W (t - I.time).toNNReal - r.W 0)

/-- the level read by the collar of the reference -/
abbrev mid (I : AnnularCut) (x : ℝ) : ℝ := (x + I.modulus) / 2

/-- `A` is the radial tip read back in the strip, with the branches of the two arguments matching -/
def RefPath (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))

/-- what the curve `A` has to do with the radial path `r`: geometry only, no field -/
def RefLine (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base ∧
    A.finish ∈ level x ∧ A.firstTime (level x) = 1 ∧
    (∃ e : PlaneRay, e.U = glued I r ∧ e.generated ∧ I.stub = e.prefixTo I.time ∧
      ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t) ∧ RefPath I x r A

def refC (p : PairParameters) : ℝ := π * chi p.q / 2 - p.ρ * lam p.q / 2


theorem ref_ordered (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) : (refWord p I).ordered := by
  obtain ⟨α, -, ha, hper, hd, -, hlim⟩ := ref_edge I hI ht
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hne : (𝓝[I.openStrip] ((I.force : ℂ) * Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    change _ ∈ closure (Complex.re ⁻¹' Ioo 0 I.modulus)
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hf : refForce I = α I.force := (hlim I.force).limUnder_eq
  have hsep : I.force - I.driver ∈ Ioo (0 : ℝ) (2 * π) := hs
  have h1 : α I.force < α I.driver := ha (by linarith [hsep.1])
  have h2 : α (I.driver + 2 * π) < α I.force := ha (by linarith [hsep.2])
  rw [hper] at h2
  have hgap : ∀ i : (refWord p I).Idx, (refWord p I).gap i = refForce I + 2 * π - (refRay I).w I.time := by
    intro i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
    push_cast; ring
  refine ⟨fun i k _ => le_of_eq (by rw [hgap i, hgap k]), fun i => ?_⟩
  rw [hgap i, hf, ← hd]
  exact ⟨by linarith, by linarith⟩

/-- the exterior chart read on the collar (the same facts as in E4) -/
theorem ref_chart (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x' : ℝ) (hx : x' ∈ Ioo 0 I.modulus) :
    DifferentiableOn ℂ (diskPoint I) (points (collar I x')) ∧ InjOn (diskPoint I) (points (collar I x')) ∧
      MapsTo (diskPoint I) (points (collar I x')) (points dWin) ∧
      ContinuousOn (diskShift p I) (points (collar I x')) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, -, -, hreg, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, hLV, hLinj, hLim⟩ := logMap_props hF hV
  set T : Set ℂ := pt ⁻¹' (I.outer.region ∩ (refRay I).domain I.time) with hT
  -- the collar lies in the image of the strip
  have hsubT : points (collar I x') ⊆ T := fun z hz => by
    obtain ⟨w, hw, hwz⟩ : pt z ∈ I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'} := interior_subset (s := pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'})) hz
    have hws : w ∈ strip I.modulus := ⟨hw.1, hw.2.trans hx.2⟩
    rw [hT, mem_preimage, ← hwz]
    show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) ∈ _
    rw [← hLpt w hws]
    exact hLV w hws
  -- a point of the strip over a point of `T`
  have hsp : ∀ z ∈ T, stripPoint I z ∈ strip I.modulus ∧
      logMap I.modulus I.map (stripPoint I z) = z := by
    intro z hz
    obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
      rw [hLim]; exact hz
    set n := ⌊w0.im / (2 * π)⌋ with hn
    set w := w0 - n * (2 * π * Complex.I) with hw
    have hwre : w.re = w0.re := by simp [hw]
    have hwim : w.im = w0.im - n * (2 * π) := by simp [hw]
    have hex : ∃ w : ℂ, w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z := by
      refine ⟨w, hwre ▸ hw0, ?_, ?_⟩
      · rw [hwim]
        show _ ∈ Ico 0 (2 * π)
        have h2 := Real.two_pi_pos
        have h3 := Int.floor_le (w0.im / (2 * π))
        have h4 := Int.lt_floor_add_one (w0.im / (2 * π))
        rw [← hn, le_div_iff₀ h2] at h3
        rw [← hn, div_lt_iff₀ h2] at h4
        exact ⟨by linarith, by linarith⟩
      · have hexp : Complex.exp (w - (I.modulus : ℂ)) = Complex.exp (w0 - (I.modulus : ℂ)) := by
          rw [show w - (I.modulus : ℂ) = w0 - (I.modulus : ℂ) - n * (2 * π * Complex.I) by
            rw [hw]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
        show I.map (pt (Complex.exp (w - (I.modulus : ℂ)))) = pt z
        rw [hexp, ← hLpt w0 hw0, hw0z]
    have h : (stripPoint I z).re ∈ Ioo 0 I.modulus ∧ (stripPoint I z).im ∈ Ico 0 fullTurn ∧
        I.logPoint (stripPoint I z) = pt z := Classical.epsilon_spec hex
    refine ⟨h.1, ?_⟩
    show value (I.logPoint (stripPoint I z)) = z
    rw [h.2.2]
    rfl
  have hext : T ⊆ (refRay I).exterior I.time := fun z hz => hz.2
  have hdp : EqOn (diskPoint I) ((refRay I).jCoord I.time) T := fun z hz => by
    have h : I.logPoint (stripPoint I z) = pt z := by
      have h1 := hLpt _ (hsp z hz).1
      rw [(hsp z hz).2] at h1
      exact h1.symm
    show value ((refRay I).j I.time (I.logPoint (stripPoint I z))) = _
    rw [h]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (((differentiableOn_jCoord hf).mono hext).congr hdp).mono hsubT
  · refine InjOn.mono hsubT fun a ha b hb h => ?_
    rw [hdp ha, hdp hb] at h
    rw [← chart_jCoord hf (hext ha), ← chart_jCoord hf (hext hb), h]
  · intro z hz
    have h := (jCoord_mem hf (hext (hsubT hz))).1
    rw [← hdp (hsubT hz)] at h
    show diskPoint I z ∈ interior (Metric.ball (0 : ℂ) 1)
    rw [Metric.isOpen_ball.interior_eq]
    exact h
  · -- the shift is a periodic function of the strip read at `stripPoint`
    obtain ⟨α, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩, hbl, -, hbp, -⟩ := ref_data hI ht
    obtain ⟨⟨hζd, -, -⟩, hζp, -, hτl, -, -, hτp⟩ := cut_lift hI
    have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
      have htot : (refWord p I).total = p.ρ := by
        change ∑ _i : Fin 1, p.ρ = p.ρ
        exact Fin.sum_univ_one _
      have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
      unfold CircleWord.strength AnnularCut.γ fullTurn
      rw [htot]
      congr 1
      unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
      field_simp
      ring
    set f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
      AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w with hfdef
    have hfc : ContinuousOn f (strip I.modulus) :=
      (((continuousOn_const.mul hac).sub (continuousOn_const.mul hbl.1)).add
        (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn))).add
        (continuousOn_const.mul hτl.1)
    have hfp : ∀ w ∈ strip I.modulus, f (w + (2 * π : ℝ) * Complex.I) = f w := fun w hw => by
      simp only [hfdef, hap w hw, hbp w hw, hζp w hw, hτp w hw, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, hs']
      ring
    have hE : Cover I.modulus (logMap I.modulus I.map) (stripPoint I) := by
      refine ⟨hLd, fun w _ => logMap_periodic _ _ w, hLinj, fun z hz => ?_, fun z hz => ?_⟩
      · exact (hsp z (hLim ▸ hz)).1
      · exact (hsp z (hLim ▸ hz)).2
    have h := hE.continuousOn_comp hfc hfp
    rw [hLim] at h
    exact (h.mono hsubT : ContinuousOn (fun z => f (stripPoint I z)) (points (collar I x')))

/-- the ray of the glued driver -/
def gluedRay (I : AnnularCut) (r : Radial) : PlaneRay :=
  ⟨glued I r, fun _ => 0, IGBlueprint.Lib.N20_0.exteriorTipM (glued I r)⟩

/-- the reference radial path continues the stub's ray: w2's glue -/
theorem ref_glue (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧ I.stub = (gluedRay I r).prefixTo I.time := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
    (v := refForce I) hp.1.1 hρ hx
  refine h.mono fun r hr => ?_
  have hU : Continuous (glued I r) := by
    unfold glued
    refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
      (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
    rintro t rfl
    simp
  have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
  have hform : ∀ t, I.time ≤ t →
      glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
    intro t htt
    have h0 : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    rcases htt.eq_or_lt with rfl | htt
    · simp
    · rw [h0]; exact if_neg (not_le.2 htt)
  obtain ⟨h1, -, h3⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
    (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
    (fun _ => ⟨le_rfl, by positivity⟩)
  exact ⟨h1, hst.trans h3.symm⟩


/-- the chart of the cut, on the closed strip -/
theorem logPoint_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hcl := hI.2.2.2.2.1.2
  have hin : MapsTo (fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ)))) {w : ℂ | w.re ∈ Ioo 0 I.modulus}
      (pt '' AnnularCut.ring I.modulus) := by
    intro w hw
    refine ⟨_, ?_, rfl⟩
    have e : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [e]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [e, Real.exp_lt_one_iff]; linarith [hw.2]
  have hc : Continuous fun w : ℂ => pt (Complex.exp (w - (I.modulus : ℂ))) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have hclos : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} = {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
    change closure (Complex.re ⁻¹' Ioo 0 I.modulus) = Complex.re ⁻¹' Icc 0 I.modulus
    rw [Complex.closure_preimage_re, closure_Ioo hm.ne]
  have h2 := hin.closure hc
  rw [hclos] at h2
  exact hcl.comp hc.continuousOn h2

/-- the open strip is carried into the exterior domain of the stub -/
theorem logPoint_domain (I : AnnularCut) (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hst : I.stub = e.prefixTo I.time) : ∀ w ∈ I.openStrip, I.logPoint w ∈ e.domain I.time := by
  intro w hw
  have hbij := hI.2.2.2.2.1.1.2.2.1
  have hmem : I.logPoint w ∈ I.region := by
    refine hbij.mapsTo ⟨_, ?_, rfl⟩
    have e1 : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
      rw [Complex.norm_exp]; simp
    have hw' : w.re ∈ Ioo 0 I.modulus := hw
    refine ⟨?_, ?_⟩
    · rw [e1]; exact Real.exp_lt_exp.2 (by linarith [hw'.1])
    · rw [e1, Real.exp_lt_one_iff]; linarith [hw'.2]
  have h2 : I.logPoint w ∈ connectedComponentIn I.stub.traceᶜ pole := not_not.1 hmem.2
  rw [hst, IGBlueprint.Lib.N23_1.prefix_trace_eq hg] at h2
  exact h2

/-- the data of `RefPath`, with the line joined after the stub read up to each of its times: it is the glued ray -/
def RefRuns (I : AnnularCut) (x : ℝ) (r : Radial) (A : Curve) : Prop :=
  ∃ τ : ℝ≥0, 0 < τ ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 τ) ∧ InjOn Pt (Icc 0 τ) ∧
    (∀ u ≤ τ, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ τ, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ (A = Curve.ofFun fun s => pt (Pt (s.toNNReal * τ))) ∧
    ∀ u ∈ Ioc 0 τ, I.stub.join ((Curve.ofFun fun s => pt (Pt (s.toNNReal * u))).map (I.logPoint ∘ value)) =
      (gluedRay I r).prefixTo (I.time + u)

/-- the glued ray, read back in the strip and stopped at the level `x`, read at every time -/
theorem ref_curve_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefRuns I x r (G r) := by
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  obtain ⟨hg, hst, -⟩ : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨α, hα, hanti, hαper, hαd, -, hlim⟩ := ref_edge I hI ht
  obtain ⟨hd, h1, hper, hinj, himg, hcpt, hmod, harg, hargOf⟩ := ref_read I hI ht
  have hUa := (IGBlueprint.Lib.N20_0.continuous_of_generated hg).1
  have hW0 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.W 0 = (refRay I).w I.time :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => h.2.2.2.2.1
  have hb : ∀ᵐ r ∂radial p.q 0 (refWord p I), (gluedRay I r).generated ∧
      (∀ t ≤ I.time, (gluedRay I r).η t = (refRay I).η t) ∧ ((gluedRay I r).inward I.time).W = r.W := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨hr, h0⟩ := hr
    have hU : Continuous (glued I r) := by
      unfold glued
      refine Continuous.if_le hUa (continuous_const.sub ((hr.cont.comp (continuous_real_toNNReal.comp
        (continuous_id.sub continuous_const))).sub continuous_const)) continuous_id continuous_const ?_
      rintro t rfl
      simp
    have heq : EqOn (refRay I).U (glued I r) (Iic I.time) := fun t h => (if_pos (show t ≤ I.time from h)).symm
    have hat : glued I r I.time = (refRay I).U I.time := if_pos le_rfl
    have hform : ∀ t, I.time ≤ t →
        glued I r t = glued I r I.time - (r.W (t - I.time).toNNReal - r.W 0) := by
      intro t htt
      rcases htt.eq_or_lt with rfl | htt
      · simp
      · rw [hat]; exact if_neg (not_le.2 htt)
    obtain ⟨g1, g2, -⟩ := IGBlueprint.Lib.N79_1Glue.generated_glue hU hg heq
      (IGBlueprint.Lib.N79_1RefTail.glue_tail hr hform) (X := fun _ => 0)
      (fun _ => ⟨le_rfl, by positivity⟩)
    refine ⟨g1, g2, funext fun u => ?_⟩
    have hwT : (gluedRay I r).w I.time = (refRay I).w I.time := by
      change -fracTurn (glued I r I.time) = -fracTurn ((refRay I).U I.time)
      rw [hat]
    have hu : (0 : ℝ) ≤ (u : ℝ) := u.2
    change (gluedRay I r).w I.time - (glued I r (I.time + u) - glued I r I.time) = r.W u
    rw [hwT, hform (I.time + u) (by linarith), add_sub_cancel_left, Real.toNNReal_coe, h0]
    ring
  have htip : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W ∧
      Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      Function.Injective (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * IGBlueprint.Lib.N23_1.radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = α I.driver := by
    have h := IGBlueprint.Lib.N79_1RefTail.ae_tip_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1 hρ hxw
    refine (h.and hW0).mono fun r hr => ?_
    obtain ⟨⟨a1, a2, a3, a4, a5⟩, a6⟩ := hr
    exact ⟨a1, a2, a3, a4, a5, a6.trans hαd.symm⟩
  obtain ⟨G, hG, hae⟩ := IGBlueprint.Lib.N79_1RefCurve.ref_curve_path hg hx
    (rfl : I.openStrip = {w : ℂ | w.re ∈ Ioo 0 I.modulus}) hd h1 hper hinj himg hcpt hα hanti hαper harg hargOf
    hlim hmod (logPoint_cont I hI) (logPoint_domain I hI hg hst) (fun w _ => rfl) htip
  refine ⟨G, hG, (hae.and (htip.and hb)).mono fun r hr => ?_⟩
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, hcont, τ, hτ, Pt, hPc, hPi, hPu, hGe, hrun⟩, ⟨-, hcov, -, hexp, -⟩, g1, g2, g3⟩ := hr
  obtain ⟨t, htt, he⟩ := hcont (gluedRay I r) g1 g2 g3
  rw [← hst] at he
  refine ⟨r1, r2, r3, r4, r5, r6, ⟨t, htt, he⟩, τ, hτ, Pt, hPc, hPi, fun u hu => ⟨(hPu u hu).1, (hPu u hu).2.1⟩, ?_, hcov,
    hGe, fun u hu => by rw [hst]; exact hrun (gluedRay I r) g1 g2 g3 u hu.1 hu.2⟩
  intro u hu h1
  refine lt_of_le_of_ne (hPu u hu).1.1 fun h0 => ?_
  have h2 := ((hPu u hu).2.2 h0.symm).1
  rw [← hexp u, Complex.norm_exp] at h1
  simp [Complex.mul_re, h2] at h1

/-- the glued ray, read back in the strip and stopped at the level `x` -/
theorem ref_curve (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I),
      (G r).Simple ∧ (G r).start = I.start false ∧ (G r).finish ∈ I.strip ∧ (G r).trace ⊆ I.strip ∪ I.base ∧
      (G r).finish ∈ level x ∧ (G r).firstTime (level x) = 1 ∧
      (∃ t > I.time, I.stub.join ((G r).map (I.logPoint ∘ value)) = (gluedRay I r).prefixTo t) ∧
      RefPath I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve_runs p I hp hI hs ht x hx
  refine ⟨G, hG, h.mono fun r hr => ?_⟩
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, -⟩ := hr
  exact ⟨r1, r2, r3, r4, r5, r6, r7, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe⟩

/-- `ref_line` with the reading of the line at every time (for 80.1) -/
theorem ref_line_runs (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) ∧ RefRuns I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve_runs p I hp hI hs ht x hx
  refine ⟨G, hG, ?_⟩
  filter_upwards [ref_glue p I hp hI hs ht, h] with r hg hc
  obtain ⟨h1, h2, h3, h4, h5, h6, hj, hR⟩ := hc
  obtain ⟨τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩ := hR
  exact ⟨⟨h1, h2, h3, h4, h5, h6, ⟨gluedRay I r, rfl, hg.1, hg.2, hj⟩,
    τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe⟩, τ, hτ, Pt, hPc, hPi, hPu, hP2, hcov, hGe, hrun⟩

/-- the radial path, read back in the strip and stopped at the level `x` -/
theorem ref_line (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    ∃ G : Radial → Curve, Measurable G ∧
      ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r) := by
  obtain ⟨G, hG, h⟩ := ref_curve p I hp hI hs ht x hx
  refine ⟨G, hG, ?_⟩
  filter_upwards [ref_glue p I hp hI hs ht, h] with r hg hc
  obtain ⟨h1, h2, h3, h4, h5, h6, hj, hP⟩ := hc
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨gluedRay I r, rfl, hg.1, hg.2, hj⟩, hP⟩

/-! ### Sub-arcs of simple curves, through representatives -/

theorem affine_mem {α β s : ℝ} (hα : α ∈ unitInterval) (hβ : β ∈ unitInterval) (hs : s ∈ unitInterval) :
    α + (β - α) * s ∈ unitInterval := by
  obtain ⟨a0, a1⟩ := hα; obtain ⟨b0, b1⟩ := hβ; obtain ⟨s0, s1⟩ := hs
  constructor <;> nlinarith

/-- a part of the curve of an injective path is the curve of an affine piece of the path -/
theorem part_rep {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hi : InjOn F unitInterval)
    (φ : unitInterval ≃o unitInterval) (hφ : ∀ t : unitInterval, (Curve.ofFun F).run t = F (φ t))
    {r s : unitInterval} (hrs : r < s) :
    (Curve.ofFun F).part r s = Curve.ofFun fun t => F ((φ r : ℝ) + ((φ s : ℝ) - (φ r : ℝ)) * t) :=
  IGBlueprint.Lib.N27_5.part_ofFun_param hF hφ hrs

/-- a part of the curve of a path, between the clock times of two times of the path, is the curve of that piece -/
theorem part_clock {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) {φ : ℝ → ℝ} (hm : MonotoneOn φ unitInterval)
    (hc : ContinuousOn φ unitInterval) (hI : MapsTo φ unitInterval unitInterval)
    (hrun : ∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s) {s1 s2 : ℝ} (h1 : s1 ∈ unitInterval)
    (h2 : s2 ∈ unitInterval) (h : s1 ≤ s2) :
    (Curve.ofFun F).part (φ s1) (φ s2) = Curve.ofFun fun u => F (s1 + (s2 - s1) * u) := by
  set p : ℝ := φ s1 with hp
  set q : ℝ := φ s2 with hq
  have haff : ∀ u ∈ unitInterval, s1 + (s2 - s1) * u ∈ unitInterval := fun u hu => affine_mem h1 h2 hu
  have hmid : ∀ u ∈ unitInterval, p ≤ φ (s1 + (s2 - s1) * u) ∧ φ (s1 + (s2 - s1) * u) ≤ q := by
    intro u hu
    have a : s1 ≤ s1 + (s2 - s1) * u := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) hu.1)
    have b : s1 + (s2 - s1) * u ≤ s2 := by
      have := mul_le_of_le_one_right (sub_nonneg.2 h) hu.2
      linarith only [this]
    exact ⟨hm h1 (haff u hu) a, hm (haff u hu) h2 b⟩
  have hpq : p ≤ q := hm h1 h2 h
  unfold Curve.part
  rcases hpq.lt_or_eq with hlt | heq
  swap
  · refine IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_
    have e : φ (s1 + (s2 - s1) * u) = p :=
      le_antisymm (heq ▸ (hmid u hu).2) (hmid u hu).1
    rw [← heq, sub_self, zero_mul, add_zero, ← e]
    exact hrun _ (haff u hu)
  set χ : ℝ → ℝ := fun u => (φ (s1 + (s2 - s1) * u) - p) / (q - p) with hχ
  have hd : 0 < q - p := sub_pos.2 hlt
  have hχI : ∀ u ∈ unitInterval, χ u ∈ unitInterval := fun u hu => by
    refine ⟨div_nonneg (sub_nonneg.2 (hmid u hu).1) hd.le, (div_le_one hd).2 ?_⟩
    linarith only [(hmid u hu).2]
  have hχc : ContinuousOn χ unitInterval :=
    ((hc.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff).sub
      continuousOn_const).div_const _
  have hχm : MonotoneOn χ unitInterval := fun u hu v hv huv => by
    have a : s1 + (s2 - s1) * u ≤ s1 + (s2 - s1) * v := by
      have := mul_le_mul_of_nonneg_left huv (sub_nonneg.2 h)
      linarith only [this]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hm (haff u hu) (haff v hv) a) p) hd.le
  have hG : ContinuousOn (fun v => (Curve.ofFun F).run (p + (q - p) * v)) unitInterval :=
    ((IGBlueprint.Lib.N1_2.continuousOn_run _).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun v hv => affine_mem (hI h1) (hI h2) hv)
  have e0 : χ 0 = 0 := by simp only [hχ, mul_zero, add_zero, ← hp, sub_self, zero_div]
  have e1 : χ 1 = 1 := by
    have : s1 + (s2 - s1) * 1 = s2 := by ring
    simp only [hχ, this, ← hq]
    exact div_self hd.ne'
  rw [← IGBlueprint.Lib.N5_2.ofFun_comp hG hχI hχc hχm e0 e1]
  refine IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_
  have e : p + (q - p) * χ u = φ (s1 + (s2 - s1) * u) := by
    simp only [hχ]
    rw [mul_div_cancel₀ _ hd.ne']; ring
  show (Curve.ofFun F).run (p + (q - p) * χ u) = F (s1 + (s2 - s1) * u)
  rw [e]
  exact hrun _ (haff u hu)

/-- the curve of an injective path is not the curve of a constant path -/
theorem not_const {H : ℝ → Sph} (hH : ContinuousOn H unitInterval) (hHi : InjOn H unitInterval) (c : Sph)
    (h : Curve.ofFun H = Curve.ofFun fun _ => c) : False := by
  obtain ⟨χ, -, -, -, -, -, hχs, hχ⟩ :=
    IGBlueprint.Lib.N11_1FinFin.clock_exists (F := fun _ : ℝ => c) continuousOn_const
  obtain ⟨ψ, hψ⟩ := IGBlueprint.Lib.N27_5.run_param hH hHi
  have hrun : ∀ t : unitInterval, H (ψ t) = c := by
    intro t
    rw [← hψ t, h]
    obtain ⟨s, hs, hst⟩ := hχs t t.2
    rw [← hst]
    exact hχ s hs
  have h01 : (ψ 0 : ℝ) = ψ 1 := hHi (ψ 0).2 (ψ 1).2 ((hrun 0).trans (hrun 1).symm)
  exact zero_ne_one (α := unitInterval) (ψ.injective (Subtype.ext h01))

/-- a simple arc of the curve of a path which need not be injective is a monotone image of a piece of the path -/
theorem sub_piece {F H : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hH : ContinuousOn H unitInterval)
    (hHi : InjOn H unitInterval) (h : (Curve.ofFun H).subarc (Curve.ofFun F)) :
    ∃ s1 ∈ unitInterval, ∃ s2 ∈ unitInterval, s1 ≤ s2 ∧
      Curve.ofFun H = Curve.ofFun fun u => F (s1 + (s2 - s1) * u) := by
  obtain ⟨p, hp, q, hq, e⟩ := h
  have hq1 : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  obtain ⟨φ, hm, hc, hI, -, -, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hF
  obtain ⟨s1, hs1, e1⟩ := hs p hp
  obtain ⟨s2, hs2, e2⟩ := hs q hq1
  rcases hq.1.lt_or_eq with hpq | hpq
  · have h12 : s1 ≤ s2 := by
      by_contra hc'
      have := hm hs2 hs1 (not_le.1 hc').le
      rw [e1, e2] at this
      exact absurd this (not_le.2 hpq)
    refine ⟨s1, hs1, s2, hs2, h12, e.symm.trans ?_⟩
    rw [← e1, ← e2]
    exact part_clock hF hm hc hI hrun hs1 hs2 h12
  · refine (not_const hH hHi ((Curve.ofFun F).run p) (e.symm.trans ?_)).elim
    subst hpq
    unfold Curve.part
    refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
    rw [sub_self, zero_mul, add_zero]

/-- a simple arc of the image of a piece of a path under an injective map comes from a simple arc of the path -/
theorem sub_lift {G : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hG : ContinuousOn G K) (hGi : InjOn G K)
    {R F : ℝ → ℂ} (hR : ContinuousOn R unitInterval) (hRm : MapsTo R unitInterval K)
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) (hFm : MapsTo F unitInterval K)
    {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (h : (Curve.ofFun fun u => pt (G (F u))).subarc (Curve.ofFun fun u => pt (G (R (σ * u))))) :
    (Curve.ofFun fun u => pt (F u)).subarc (Curve.ofFun fun u => pt (R u)) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hσI : σ ∈ unitInterval := ⟨hσ.1.le, hσ.2⟩
  have hσm : ∀ u ∈ unitInterval, σ * u ∈ unitInterval := fun u hu =>
    ⟨mul_nonneg hσ.1.le hu.1, mul_le_one₀ hσ.2 hu.1 hu.2⟩
  have c1 : ContinuousOn (fun u => pt (G (R (σ * u)))) unitInterval :=
    hpt.comp_continuousOn (hG.comp (hR.comp (continuous_const.mul continuous_id).continuousOn hσm)
      fun u hu => hRm (hσm u hu))
  have c2 : ContinuousOn (fun u => pt (G (F u))) unitInterval := hpt.comp_continuousOn (hG.comp hF hFm)
  have i2 : InjOn (fun u => pt (G (F u))) unitInterval := fun v hv w hw ee =>
    hFi hv hw (hGi (hFm hv) (hFm hw) (OnePoint.coe_injective ee))
  obtain ⟨s1, hs1, s2, hs2, h12, e⟩ := sub_piece c1 c2 i2 h
  set α : ℝ := σ * s1 with hα
  set β : ℝ := σ * s2 with hβ
  have hαI : α ∈ unitInterval := hσm _ hs1
  have hβI : β ∈ unitInterval := hσm _ hs2
  have haff : ∀ u ∈ unitInterval, α + (β - α) * u ∈ unitInterval := fun u hu => affine_mem hαI hβI hu
  have hA : ContinuousOn (fun u => R (α + (β - α) * u)) unitInterval :=
    hR.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn haff
  have e' : (Curve.ofFun fun u => pt (G (F u))) = Curve.ofFun fun u => pt (G (R (α + (β - α) * u))) := by
    refine e.trans (IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_)
    show pt (G (R (σ * (s1 + (s2 - s1) * u)))) = pt (G (R (α + (β - α) * u)))
    rw [show σ * (s1 + (s2 - s1) * u) = α + (β - α) * u by rw [hα, hβ]; ring]
  -- undo the map
  set Ψ : ℂ → ℂ := Function.invFunOn G K with hΨ
  have hleft : ∀ z ∈ K, Ψ (G z) = z := fun z hz => hGi.leftInvOn_invFunOn hz
  have hGK : IsCompact (G '' K) := hK.image_of_continuousOn hG
  have hΨc : ContinuousOn Ψ (G '' K) := by
    haveI := isCompact_iff_compactSpace.1 hK
    have hGr : Continuous (K.restrict G) := hG.domRestrict
    have hcl : ∀ t : Set ℂ, IsClosed t → IsClosed (Ψ ⁻¹' t ∩ G '' K) := by
      intro t ht
      have e : Ψ ⁻¹' t ∩ G '' K = G '' (K ∩ t) := by
        apply Subset.antisymm
        · rintro y ⟨hy, z, hz, rfl⟩
          rw [mem_preimage, hleft z hz] at hy
          exact ⟨z, ⟨hz, hy⟩, rfl⟩
        · rintro y ⟨z, ⟨hz, hzt⟩, rfl⟩
          exact ⟨by rw [mem_preimage, hleft z hz]; exact hzt, z, hz, rfl⟩
      rw [e]
      exact ((hK.inter_right ht).image_of_continuousOn (hG.mono inter_subset_left)).isClosed
    exact continuousOn_iff_isClosed.2 fun t ht => ⟨_, hcl t ht, by
      rw [inter_assoc, inter_self]⟩
  have hK' : ∀ v ∈ unitInterval, ∀ w : ℝ → ℂ, MapsTo w unitInterval K → (G ∘ w) v ∈ G '' K :=
    fun v hv w hw => ⟨w v, hw hv, rfl⟩
  have hAm : MapsTo (fun u => R (α + (β - α) * u)) unitInterval K := fun u hu => hRm (haff u hu)
  have h1 := IGBlueprint.Lib.N79_1.map_ofFun_pt (ζ := G ∘ F) (f := Ψ) (K := G '' K) (hG.comp hF hFm)
    (fun v hv => hK' v hv F hFm) hΨc
  have h2 := IGBlueprint.Lib.N79_1.map_ofFun_pt (ζ := G ∘ fun u => R (α + (β - α) * u)) (f := Ψ) (K := G '' K)
    (hG.comp hA hAm) (fun v hv => hK' v hv _ hAm) hΨc
  have e'' : (Curve.ofFun fun u => pt (F u)) = Curve.ofFun fun u => pt (R (α + (β - α) * u)) := by
    refine (IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_).trans (h1.symm.trans
      ((congrArg (fun c : Curve => c.map (atInfinity Ψ)) e').trans (h2.trans
        (IGBlueprint.Lib.N46_1.ofFun_congr fun u hu => ?_))))
    · exact congrArg pt (hleft _ (hFm hu)).symm
    · exact congrArg pt (hleft _ (hAm hu))
  have hRs : ContinuousOn (fun u => pt (R u)) unitInterval := hpt.comp_continuousOn hR
  obtain ⟨ψ, hm, hc, hI, -, -, -, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hRs
  have hαβ : α ≤ β := mul_le_mul_of_nonneg_left h12 hσ.1.le
  refine ⟨ψ α, hI hαI, ψ β, ⟨hm hαI hβI hαβ, (hI hβI).2⟩, ?_⟩
  exact (part_clock hRs hm hc hI hrun hαI hβI hαβ).trans e''.symm

/-! ### The interior clause (MERGE): a statement about the disk coupling alone, and its move to the strip -/

/-- the disk field with the argument of the insertion, in the branch at the angle `β` -/
def diskAngular (s β : ℝ) (O : Window) (φ : DiskField) : Fld O :=
  pullAdd O id (fun ζ => s * (β + Complex.arg (ζ * Complex.exp (-(β : ℂ) * Complex.I)))) φ

/-- the ray of the disk field from `z` up to its first exit from `V`: the function of `RayVersion`, angle `0` -/
def diskRay (p : PairParameters) (s β : ℝ) (V O U : Window) (z : ℂ) (φ : DiskField) : Curve :=
  (Classical.epsilon (AnnularCut.RayVersion p V O U z)
    (moveField (around O z) z 0 (diskAngular s β O φ))).map (translate z)

/-- near each of its points in `Ω` the radial path runs, for an arbitrarily short time, along a ray of the disk
field from a point of the family `Z` -/
def DiskFollowed (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) : Prop :=
  ∀ t : ℝ≥0, 0 < t → radialTip r.W t ∈ Ω → ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the form of `DiskFollowed` for the line stopped at `σ`: the arcs end before `σ` -/
theorem followed_before {p : PairParameters} {s : ℝ} {Ω : Set ℂ} {Z : ℕ → ℂ} {r : Radial} {φ : DiskField}
    (h : DiskFollowed p s Ω Z r φ) (σ : ℝ≥0) (t : ℝ≥0) (ht : 0 < t) (hσ : t < σ) (hΩ : radialTip r.W t ∈ Ω)
    (N : Set ℂ) (hN : N ∈ 𝓝 (radialTip r.W t)) (e : ℝ) (he : 0 < e) :
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ b < σ ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ) := by
  have hts : (0 : ℝ) < σ - t := sub_pos.2 (by exact_mod_cast hσ)
  obtain ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    h t ht hΩ N hN (min e (σ - t)) (lt_min he hts)
  have hm := min_le_left e ((σ : ℝ) - t)
  have hm' := min_le_right e ((σ : ℝ) - t)
  exact ⟨n, c, δ, η, ε, β, a, b, h1, h2, h3, h4, h5, h6, h7, h8, by linarith, by linarith, by linarith,
    h11.trans_le hm, h12, h13⟩

/-- the clause of `DiskFollowed` at the time `t` -/
def FollowedAt (p : PairParameters) (s : ℝ) (Ω : Set ℂ) (Z : ℕ → ℂ) (r : Radial) (φ : DiskField) (t : ℝ≥0) : Prop :=
  ∀ N ∈ 𝓝 (radialTip r.W t), ∀ e : ℝ, 0 < e →
    ∃ (n : ℕ) (c : ℂ) (δ η ε β : ℚ) (a b : ℝ), ratPoint c ∧ δ < η ∧ η < ε ∧ Metric.ball c ε ⊆ N ∩ Ω ∧
      Z n ∈ Metric.ball c δ ∧ 0 < a ∧ a < t ∧ (t : ℝ) < b ∧ t - e < a ∧ b < t + e ∧
      |(β : ℝ) - (IGBlueprint.Lib.N23_1.radialCoverTip r.W a.toNNReal).re| < e ∧
      (∀ ζ ∈ Metric.ball c ε, 0 < (ζ * Complex.exp (-((β : ℝ) : ℂ) * Complex.I)).re) ∧
      (Curve.ofFun fun u => pt (radialTip r.W (a + (b - a) * u).toNNReal)).subarc
        (diskRay p s β (win (Metric.ball c δ)) (win (Metric.ball c η)) (win (Metric.ball c ε)) (Z n) φ)

/-- the line of the coupling of the word `a` follows the rays of every dense family -/
def FollowedFor (p : PairParameters) (L : CircleWord → Measure DiskPair) (a : CircleWord) : Prop :=
  ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ D \ {0} → ∀ Z : ℕ → ℂ, Ω ⊆ closure (range Z ∩ Ω) →
    ∀ᵐ y ∂L a, DiskFollowed p (a.strength p.q) Ω Z y.1 y.2


section RayMembers

open Metric LQGMetric InteractingSLE.GFF

/-! ### The members of the rays (22.1), and the move of the chart

The one borrowed fact is the plane graph property of a flow seed (28.3, proved in the tree modulo its external
results; its module cannot be imported next to Joint3). -/

theorem around_disc (c z : ℂ) (r : ℝ) : around (win (ball c r)) z = win (ball (c-z) r) := by
  have hp : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq
  have ht : win (ball c r) ≠ ⊤ := by
    intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [hp] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  rw [around, ite_eq_right ht, hp]
  congr 1
  ext w
  simp [mem_ball, dist_eq_norm, sub_sub_eq_add_sub]

theorem points_disc (c : ℂ) (r : ℝ) : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq

/-- Two discs about one point. -/
theorem disc_compactly (c : ℂ) {d e : ℝ} (hd : 0 < d) (h : d < e) :
    insideCompactly (win (ball c d)) (win (ball c e)) := by
  unfold insideCompactly
  rw [points_disc, points_disc, closure_ball c hd.ne']
  exact ⟨isCompact_closedBall c d, closedBall_subset_ball h⟩

theorem disc_exitWindow {c : ℂ} {d e : ℝ} (h0 : (0 : ℂ) ∈ ball c d) (h : d < e) :
    exitWindow (win (ball c d)) (win (ball c e)) := by
  have hd : 0 < d := pos_of_mem_ball h0
  refine ⟨by rw [points_disc]; exact h0, ?_, disc_compactly c hd h⟩
  rw [points_disc]
  exact (convex_ball c d).isConnected ⟨0,h0⟩

theorem disc_properData {c : ℂ} {r : ℝ} (h0 : (0 : ℂ) ∈ ball c r) :
    properData (win (ball c r)) (fun _ => 0) := by
  have hr : 0 < r := pos_of_mem_ball h0
  have hfar : Disjoint (points (win (ball c r))) (ball (c+((2*r+1 : ℝ) : ℂ)) 1) := by
    rw [points_disc]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine ⟨⟨⟨0, by rw [points_disc]; exact h0⟩, IGBlueprint.Lib.N22_1.zbAdmissible_of_disjoint_ball one_pos hfar⟩, ?_, ?_, ?_, ?_⟩
  · rw [points_disc]
    exact (convex_ball c r).isConnected ⟨0,h0⟩
  · rw [points_disc]
    exact h0
  · intro h
    have h1 : points (win (ball c r)) = univ := by rw [h]; rfl
    rw [points_disc] at h1
    have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ h2
  · exact fun x _ => ⟨contDiffAt_const, Eventually.of_forall fun _ => by simp⟩

/-- **A member, from 22.1.** `V`, `O`, `U` are discs about `c` with radii `d < e < ε`, and `z` lies in the smallest one.
The one hypothesis is the plane graph property of the flow seed. -/
theorem ray_member_of_planeGraph (q : ℝ) (hq : flowing q) (hg : PlaneGraph (.flow q 0 0)) (c z : ℂ) {d e ε : ℝ}
    (hz : z ∈ ball c d) (h1 : d < e) (h2 : e < ε) :
    let V := win (ball c d)
    let O := win (ball c e)
    let U := win (ball c ε)
    ∃ F : Fld (around O z) → Curve, Measurable F ∧ properData (around U z) (fun _ => 0) ∧
      ∀ᵐ x ∂exitJoint (.flow q 0 0) (fun _ => 0) (around V z) (around U z),
        F (restrictField (around O z) x.2) = x.1.exitPath (around V z) := by
  intro V O U
  have h0 : (0 : ℂ) ∈ ball (c-z) d := by
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hz
    rwa [zero_sub, neg_sub]
  have hd : 0 < d := pos_of_mem_ball h0
  have hV : around V z = win (ball (c-z) d) := around_disc c z d
  have hO : around O z = win (ball (c-z) e) := around_disc c z e
  have hU : around U z = win (ball (c-z) ε) := around_disc c z ε
  have hpr : properData (around U z) (fun _ => 0) := by
    rw [hU]
    exact disc_properData (ball_subset_ball (h1.trans h2).le h0)
  have hVU : exitWindow (around V z) (around U z) := by
    rw [hV, hU]; exact disc_exitWindow h0 (h1.trans h2)
  have hOU : exitWindow (around O z) (around U z) := by
    rw [hO, hU]; exact disc_exitWindow (ball_subset_ball h1.le h0) h2
  have hVO : insideCompactly (around V z) (around O z) := by
    rw [hV, hO]; exact disc_compactly _ hd h1
  obtain ⟨_, f, hf, hae⟩ :=
    (((n22_1 _ (around U z) (fun _ => 0) (IGBlueprint.Lib.PlaneTurn.flow_good hq) hpr).1 _ hVU).2.2
      _ hOU hVO).2 hg
  exact ⟨fun h => f (reduceField _ h), hf.comp (fun _ hs => hs), hpr, hae⟩

/-- the annular map is differentiable, one to one up to the period, and takes the strip into itself -/
theorem cut_chart (I : AnnularCut) (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, pt (value (I.logPoint w)) = I.logPoint w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, value (I.logPoint w) = value (I.logPoint w') →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) := by
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨-, hF, -, -, -, -, -, hpole, -, -, -⟩ := cut_data hI he.1 he.2.1
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, -⟩ := logMap_props hF hV
  exact ⟨hLd, hLpt, hLinj⟩

/-- the shift of the disk field, read on the strip, has the period of the strip -/
theorem shift_periodic (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked) (ht : TipRead I) :
    ∀ w ∈ strip I.modulus, ∀ j : ℤ,
      let f : ℂ → ℝ := fun w => (refWord p I).strength p.q * refArg I w - chi p.q * refTurn I w +
        AnnularCut.γ p * (I.diskLift w).im + chi p.q * I.diskTurn w
      f (w + (j * (2 * π) : ℝ) * Complex.I) = f w := by
  intro w hw j f
  obtain ⟨α, -, -, -, -, -, -, ⟨-, -, -, hap, -⟩, -, -, hbp, -⟩ := ref_data hI ht
  obtain ⟨-, hζp, -, -, -, -, hτp⟩ := cut_lift hI
  have hs' : (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
    have htot : (refWord p I).total = p.ρ := by
      change ∑ _i : Fin 1, p.ρ = p.ρ
      exact Fin.sum_univ_one _
    have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
    unfold CircleWord.strength AnnularCut.γ fullTurn
    rw [htot]
    congr 1
    unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
    field_simp
    ring
  have hmem : ∀ v ∈ strip I.modulus, ∀ k : ℤ, v + (k * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    intro v hv k
    have e : (v + (k * (2 * π) : ℝ) * Complex.I).re = v.re := by simp
    change _ ∈ Ioo 0 I.modulus
    rw [e]; exact hv
  have h1 : ∀ v ∈ strip I.modulus, f (v + (2 * π : ℝ) * Complex.I) = f v := fun v hv => by
    simp only [f, hap v hv, hbp v hv, hζp v hv, hτp v hv, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, hs']
    ring
  have hper : Function.Periodic (fun k : ℤ => f (w + (k * (2 * π) : ℝ) * Complex.I)) 1 := by
    intro k
    have e : w + (((k + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I =
        (w + ((k : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by
      push_cast; ring
    change f (w + (((k + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I) = _
    rw [e]
    exact h1 _ (hmem w hw k)
  have h := hper.int_mul_eq j
  simpa using h

/-- an injective holomorphic function is open -/
theorem isOpen_image_univalent {g : ℂ → ℂ} {s t : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) (hto : IsOpen t) (hts : t ⊆ s) : IsOpen (g '' t) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have han := hg.analyticAt (hs.mem_nhds (hts hz))
  rw [← han.hasStrictDerivAt.map_nhds_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi (hts hz))]
  exact image_mem_map (hto.mem_nhds hz)

theorem differentiableOn_inverse {g : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hg : DifferentiableOn ℂ g s)
    (hi : InjOn g s) : DifferentiableOn ℂ (Function.invFunOn g s) (g '' s) := by
  rintro _ ⟨z, hz, rfl⟩
  set h := Function.invFunOn g s with hh
  have hhg : ∀ x ∈ s, h (g x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hW : IsOpen (g '' s) := isOpen_image_univalent hs hg hi hs Subset.rfl
  have hc : ContinuousAt h (g z) := by
    rw [ContinuousAt, hhg z hz]
    intro N hN
    rw [mem_map]
    obtain ⟨t, ht, hto, hzt⟩ := _root_.mem_nhds_iff.1 (inter_mem hN (hs.mem_nhds hz))
    have hts : t ⊆ s := fun x hx => (ht hx).2
    refine mem_of_superset ((isOpen_image_univalent hs hg hi hto hts).mem_nhds ⟨z, hzt, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, hhg x (hts hx)]
    exact (ht hx).1
  have hd : HasDerivAt g (deriv g z) (h (g z)) := by
    rw [hhg z hz]
    exact (hg.differentiableAt (hs.mem_nhds hz)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝 (g z), g (h y) = y := by
    filter_upwards [hW.mem_nhds ⟨z, hz, rfl⟩] with y hy
    exact Function.invFunOn_eq hy
  exact (HasDerivAt.of_local_left_inverse hc hd
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hs hg hi hz) hev).differentiableAt.differentiableWithinAt


end RayMembers

theorem ae_map_pair {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {P : Measure DiskPair}
    [IsFiniteMeasure P] {Ψ : DiskPair → C} (hΨ : Measurable Ψ)
    (hc : ∀ᵐ y ∂P, Continuous y.1.W ∧ ∀ i, Continuous (y.1.V i)) {q : C → Prop}
    (h : ∀ᵐ y ∂P, q (Ψ y)) : ∀ᵐ z ∂P.map Ψ, q z := by
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  let X : DiskPair → IGBlueprint.Lib.N21_1Pair.RadialCode × DiskField := fun y =>
    (IGBlueprint.Lib.N21_1Pair.encodeRadial y.1, y.2)
  let D : IGBlueprint.Lib.N21_1Pair.RadialCode × DiskField → DiskPair := fun c =>
    (IGBlueprint.Lib.N21_1Pair.decodeRadial c.1, c.2)
  have hX : Measurable X :=
    (IGBlueprint.Lib.N21_1Pair.measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D :=
    (IGBlueprint.Lib.N21_1Pair.measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd
  have hDX : ∀ᵐ y ∂P, D (X y) = y := by
    filter_upwards [hc] with y hy
    exact Prod.ext (IGBlueprint.Lib.N21_1Pair.decodeRadial_encode hy) rfl
  have h1 : P.map Ψ = (P.map X).map (Ψ ∘ D) := by
    rw [Measure.map_map (hΨ.comp hD) hX]
    exact Measure.map_congr (hDX.mono fun y hy => by simp only [Function.comp_apply, hy])
  have h2 : ∀ᵐ c ∂P.map X, q (Ψ (D c)) := by
    refine IGBlueprint.Lib.RadTransfer.ae_map_of_leftInverse hX hD (R := {c | X (D c) = c})
      (measurableSet_eq_fun (hX.comp hD) measurable_id) (fun c hc => hc)
      (hDX.mono fun y hy => ⟨show X (D (X y)) = X y by rw [hy], hy⟩) (p := fun c => q (Ψ (D c))) ?_
    filter_upwards [h, hDX] with y hy he
    rw [he]; exact hy
  rw [h1]
  exact IGBlueprint.Lib.AeFactor.ae_map_of_ae (hΨ.comp hD) h2


def foreWord (p : PairParameters) (I : AnnularCut) : CircleWord :=
  IGBlueprint.Lib.N79_1F.forceWord ((refRay I).w I.time) (refForce I) p.right p.left

theorem fore_data (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    -2 < p.right ∧ -2 < p.left ∧ (refRay I).w I.time - refForce I ∈ Icc 0 (2 * π) ∧
      (foreWord p I).ordered ∧ (foreWord p I).strength p.q = (refWord p I).strength p.q ∧
      ∀ C : ℝ, (foreWord p I).harmonic p.q C = (refWord p I).harmonic p.q C := by
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hR : -2 < p.right := by
    have := div_pos hp.2.1 hl
    unfold PairParameters.right; linarith
  have hL : -2 < p.left := by
    have := div_pos (sub_pos.2 hp.2.2) hl
    unfold PairParameters.left; linarith
  have hx : (refRay I).w I.time - refForce I ∈ Icc 0 (2 * π) := by
    have h := (ref_ordered p I hp hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rw [e] at h
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have htot : (foreWord p I).total = (refWord p I).total := by
    have h1 : (refWord p I).total = p.ρ := Fin.sum_univ_one _
    rw [h1]
    unfold foreWord
    rw [IGBlueprint.Lib.N79_1F.forceWord_total]
    unfold PairParameters.ρ; ring
  refine ⟨hR, hL, hx, IGBlueprint.Lib.N79_1F.forceWord_ordered hx, ?_, fun C => ?_⟩
  · unfold CircleWord.strength; rw [htot]
  · unfold foreWord
    rw [IGBlueprint.Lib.N79_1F.forceWord_harmonic]
    have e : p.right + p.left + 2 = p.ρ := by unfold PairParameters.ρ; ring
    rw [e]
    rfl


open Metric in
/-- the logarithm chart takes the strip into the window of the strip -/
theorem chart_window (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) :
    MapsTo (fun w => value (I.logPoint w)) (strip I.modulus) (points I.window) := by
  intro u hu
  have hu1 : 0 < u.re := hu.1
  have hu2 : u.re < I.modulus := hu.2
  set x' : ℝ := (u.re + I.modulus) / 2 with hx'
  have hx : x' ∈ Ioo 0 I.modulus := ⟨by rw [hx']; linarith, by rw [hx']; linarith⟩
  have hwin : collar I x' ≤ I.window := (collar_equivalent p I hp hI hs ht x' hx).2.1
  obtain ⟨hLd, hLpt, hLinj⟩ := cut_chart I hI ht
  set r : ℝ := min (min u.re (x' - u.re)) 1 with hr
  have hr0 : 0 < r := lt_min (lt_min hu1 (by rw [hx']; linarith)) one_pos
  have hBx : ∀ v ∈ ball u r, v.re ∈ Ioo 0 x' := by
    intro v hv
    rw [mem_ball, dist_eq_norm] at hv
    have h1 := (Complex.abs_re_le_norm (v - u)).trans_lt hv
    rw [Complex.sub_re, abs_lt] at h1
    have h2 : r ≤ u.re := (min_le_left _ _).trans (min_le_left _ _)
    have h3 : r ≤ x' - u.re := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hBS : ball u r ⊆ strip I.modulus := fun v hv => ⟨(hBx v hv).1, (hBx v hv).2.trans hx.2⟩
  have hLi : InjOn (fun w => value (I.logPoint w)) (ball u r) := by
    intro a ha b hb e
    obtain ⟨j, hj⟩ := hLinj a (hBS ha) b (hBS hb) e
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a u
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      have hr1 : r ≤ 1 := min_le_right _ _
      linarith [Real.pi_gt_three]
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hopen : IsOpen ((fun w => value (I.logPoint w)) '' ball u r) :=
    isOpen_image_univalent isOpen_ball (hLd.mono hBS) hLi isOpen_ball Subset.rfl
  have hsub : (fun w => value (I.logPoint w)) '' ball u r ⊆ pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x'}) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hBx v hv, (hLpt v (hBS hv)).symm⟩
  exact hwin (interior_maximal hsub hopen (mem_image_of_mem _ (mem_ball_self hr0)))

open Metric in
/-- the ray of angle `d` of a field is the ray of angle 0 of the field plus `d` -/
theorem localRay_shift (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (s : Bool) (V U : Window) (c z : ℂ) (η : ℚ) (hη : (η : ℝ) < π)
    (hsub : ball c (η : ℝ) ⊆ strip I.modulus) (h : Fld I.window) :
    I.localRay p s V (win (ball c η)) U z h =
      I.localRay p false V (win (ball c η)) U z (shift h (AnnularCut.pathAngle p s * chi p.q)) := by
  unfold AnnularCut.localRay
  have h0 : AnnularCut.pathAngle p false * chi p.q = 0 := by simp [AnnularCut.pathAngle]
  rw [h0]
  set d : ℝ := AnnularCut.pathAngle p s * chi p.q with hdd
  obtain ⟨hLd, -, hLinj⟩ := cut_chart I hI ht
  obtain ⟨⟨hζd, -, -⟩, -, -, hτl, -, -, -⟩ := cut_lift hI
  set L : ℂ → ℂ := fun w => value (I.logPoint w) with hL
  set g1 : ℂ → ℝ := fun w => -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w with hg1d
  have hg1c : ContinuousOn g1 (strip I.modulus) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hζd.continuousOn)).sub
      (continuousOn_const.mul hτl.1)
  have hpO0 : points (win (ball c (η : ℝ))) = ball c η := points_disc _ _
  have hLd0 : DifferentiableOn ℂ L (points (win (ball c (η : ℝ)))) := by rw [hpO0]; exact hLd.mono hsub
  have hLi0 : InjOn L (points (win (ball c (η : ℝ)))) := by
    rw [hpO0]
    intro a ha b hb e
    obtain ⟨j, hj⟩ := hLinj a (hsub ha) b (hsub hb) e
    have h4 : ‖b - a‖ < 2 * π := by
      have := dist_triangle_right b a c
      rw [dist_eq_norm] at this
      rw [mem_ball] at ha hb
      linarith
    have h5 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(j : ℝ)| < 1 := by
      rw [h5] at h4
      exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h4
    have h7 : j = 0 := by
      have : |j| < 1 := by exact_mod_cast h6
      exact Int.abs_lt_one_iff.1 this
    rw [hj, h7]; simp
  have hLm0 : MapsTo L (points (win (ball c (η : ℝ)))) (points I.window) := by
    rw [hpO0]; exact (chart_window p I hp hI hs ht).mono_left hsub
  have hpO : points (around (win (ball c η)) z) = ball (c - z) η := by rw [around_disc, points_disc]
  have hsh : DifferentiableOn ℂ (fun u => u + z) (points (around (win (ball c η)) z)) :=
    (differentiable_id.add_const z).differentiableOn
  have hshi : InjOn (fun u => u + z) (points (around (win (ball c η)) z)) := fun u _ v _ e =>
    add_right_cancel e
  have hshm : MapsTo (fun u => u + z) (points (around (win (ball c η)) z)) (points (win (ball c (η : ℝ)))) := by
    intro u hu
    rw [hpO] at hu; rw [hpO0]
    rw [mem_ball, dist_eq_norm] at hu ⊢
    rwa [sub_sub_eq_add_sub] at hu
  have hang : I.angularField p (shift h d) (win (ball c η)) = shift (I.angularField p h (win (ball c η))) d := by
    change pullAdd (win (ball c (η : ℝ))) L g1 (shift h d) = shift (pullAdd (win (ball c (η : ℝ))) L g1 h) d
    rw [IGBlueprint.Lib.PlaneTurn.pullAdd_shift hLd0 hLi0 hLm0 (hg1c.mono (by rw [hpO0]; exact hsub)) d 0
      (g' := g1) (fun _ _ => (sub_zero _).symm) h, sub_zero]
  have hmv : ∀ A : Fld (win (ball c (η : ℝ))), moveField (around (win (ball c η)) z) z d A =
      shift (moveField (around (win (ball c η)) z) z 0 A) d := by
    intro A
    have h0s : shift A 0 = A := by
      refine DFunLike.ext _ _ fun φ => ?_
      rw [IGBlueprint.Lib.N25_2Pin.shift_apply]; ring
    unfold moveField
    have := IGBlueprint.Lib.PlaneTurn.pullAdd_shift hsh hshi hshm (g := fun _ => (0 : ℝ)) continuousOn_const 0 (-d)
      (g' := fun _ => d) (fun _ _ => by simp) A
    rwa [h0s, zero_sub, neg_neg] at this
  have hmv0 : ∀ A : Fld (win (ball c (η : ℝ))), moveField (around (win (ball c η)) z) z 0 (shift A d) =
      shift (moveField (around (win (ball c η)) z) z 0 A) d := by
    intro A
    unfold moveField
    rw [IGBlueprint.Lib.PlaneTurn.pullAdd_shift hsh hshi hshm continuousOn_const d 0 (g' := fun _ => (0 : ℝ))
      (fun _ _ => (sub_zero _).symm) A, sub_zero]
  rw [hmv, hang, hmv0]

/-- adding and taking away the same constant -/
theorem shift_back {V : Window} (g : Fld V) (c : ℝ) : shift (shift g (-c)) c = g := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [IGBlueprint.Lib.N25_2Pin.shift_apply, IGBlueprint.Lib.N25_2Pin.shift_apply]
  ring


theorem transfer {H K C : Type*} [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] (μ : Measure H) [IsProbabilityMeasure μ] (r : H → K)
    (hr : Measurable r) (ν' : Measure (K × C)) [IsFiniteMeasure ν'] (hac : μ.map r ≪ ν'.fst)
    {R : H → C → Prop} (hR : ∀ᵐ y ∂ν', ∀ h, r h = y.1 → R h y.2) :
    ∃ ν : Measure (H × C), IsProbabilityMeasure ν ∧ ν.fst = μ ∧ ∀ᵐ y ∂ν, R y.1 y.2 := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h0 : ∀ᵐ k ∂ν'.fst, ν'.condKernel k (Prod.mk k ⁻¹' N) = 0 := by
    have e1 : (ν'.fst ⊗ₘ ν'.condKernel) N = 0 := by rw [ν'.disintegrate ν'.condKernel]; exact hN0
    rw [Measure.compProd_apply hN] at e1
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)).1 e1
  have h1 : ∀ᵐ h ∂μ, ν'.condKernel (r h) (Prod.mk (r h) ⁻¹' N) = 0 :=
    ae_of_ae_map hr.aemeasurable (hac.ae_le h0)
  set κ : Kernel H C := ν'.condKernel.comap r hr with hκ
  refine ⟨μ ⊗ₘ κ, inferInstance, Measure.fst_compProd _ _, ?_⟩
  have hM : MeasurableSet ((fun y : H × C => (r y.1, y.2)) ⁻¹' N) :=
    ((hr.comp measurable_fst).prodMk measurable_snd) hN
  have h2 : (μ ⊗ₘ κ) ((fun y : H × C => (r y.1, y.2)) ⁻¹' N) = 0 := by
    rw [Measure.compProd_apply hM]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hM)).2 ?_
    filter_upwards [h1] with h hh
    rw [hκ, Kernel.comap_apply]
    exact hh
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) h2
  exact hsub (fun hc => hy (hc y.1 rfl))


theorem stopped_unique {L : Set Sph} {A B : Curve} (h : A.Prefix B) (hA : A.finish ∈ L)
    (hB : B.firstTime L = 1) : A = B := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [IGBlueprint.Lib.N31_6.finish_part] at hA
  have h1 : B.firstTime L ≤ t := by
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, hA⟩)
    rintro u (rfl | hu)
    · exact zero_le_one
    · exact hu.1.1
  rw [le_antisymm ht.2 (hB ▸ h1), IGBlueprint.Lib.N1_1.part_zero_one]

/-- A coupling whose second variable is determined by the first gives a measurable function. -/
theorem point_mass {H C : Type*} [MeasurableSpace H] [MeasurableSpace C] [StandardBorelSpace C]
    [Nonempty C] (ν : Measure (H × C)) [IsFiniteMeasure ν] {R : H → C → Prop}
    (hR : ∀ᵐ y ∂ν, R y.1 y.2) (huniq : ∀ᵐ h ∂ν.fst, ∀ a b, R h a → R h b → a = b) :
    ∃ F : H → C, Measurable F ∧ ∀ᵐ h ∂ν.fst, R h (F h) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real C
  refine ⟨fun h => he.invFun (∫ a, e a ∂ν.condKernel h), ?_, ?_⟩
  · exact he.measurable_invFun.comp
      (he.measurable.stronglyMeasurable.integral_kernel (κ := ν.condKernel)).measurable
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hR)
  have h0 : ∀ᵐ h ∂ν.fst, ν.condKernel h (Prod.mk h ⁻¹' N) = 0 := by
    have e1 : (ν.fst ⊗ₘ ν.condKernel) N = 0 := by rw [ν.disintegrate ν.condKernel]; exact hN0
    rw [Measure.compProd_apply hN] at e1
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)).1 e1
  filter_upwards [h0, huniq] with h hh hu
  set T : Set C := (Prod.mk h ⁻¹' N)ᶜ with hT
  have hTm : MeasurableSet T := (measurable_prodMk_left hN).compl
  have hTR : ∀ a ∈ T, R h a := fun a ha => by
    by_contra hc
    exact ha (hsub hc)
  have h1 : ∀ᵐ a ∂ν.condKernel h, a ∈ T := by
    rw [ae_iff]
    have : {a | a ∉ T} = Prod.mk h ⁻¹' N := by ext a; simp [hT]
    rw [this]; exact hh
  obtain ⟨a0, ha0⟩ := h1.exists
  have h2 : (fun a => e a) =ᵐ[ν.condKernel h] fun _ => e a0 := by
    filter_upwards [h1] with a ha
    rw [hu a a0 (hTR a ha) (hTR a0 ha0)]
  have h3 : (∫ a, e a ∂ν.condKernel h) = e a0 := by
    rw [integral_congr_ae h2]; simp
  show R h (he.invFun (∫ a, e a ∂ν.condKernel h))
  rw [h3, he.leftInverse_invFun]
  exact hTR a0 ha0


theorem trace_bound (I : AnnularCut) (hm : 0 < I.modulus) (A : Curve) (hT : A.trace ⊆ I.strip ∪ I.base) :
    ∃ M < I.modulus, ∀ w : ℂ, pt w ∈ A.trace → w.re ≤ M := by
  have he : Topology.IsEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe.isEmbedding
  have hc : IsCompact (pt ⁻¹' A.trace) := by
    refine he.isCompact_iff.2 ?_
    have : pt '' (pt ⁻¹' A.trace) = A.trace := by
      refine image_preimage_eq_of_subset fun y hy => ?_
      rcases hT hy with ⟨w, _, rfl⟩ | ⟨w, _, rfl⟩ <;> exact ⟨w, rfl⟩
    rw [this]; exact IGBlueprint.Lib.N4_1.isCompact_trace A
  have hlt : ∀ w : ℂ, pt w ∈ A.trace → w.re < I.modulus := by
    intro w hw
    rcases hT hw with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · rw [← he.injective e]; exact hz.2
    · rw [← he.injective e, show z.re = 0 from hz]; exact hm
  rcases (pt ⁻¹' A.trace).eq_empty_or_nonempty with h0 | h0
  · refine ⟨I.modulus - 1, by linarith, fun w hw => ?_⟩
    have : w ∈ pt ⁻¹' A.trace := hw
    rw [h0] at this; exact this.elim
  · obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn h0 Complex.continuous_re.continuousOn
    exact ⟨z.re, hlt z hz, fun w hw => hmax hw⟩


theorem subarc_initial_of (X : Curve) {p q v : ℝ} (hp : p ∈ unitInterval) (hq : q ∈ Icc p 1)
    (hv : v ∈ unitInterval) : ((X.part p q).part 0 v).subarc X := by
  set G : ℝ → Sph := fun u => X.run (p + (q - p) * u) with hG
  have hq1 : q ∈ unitInterval := ⟨hp.1.trans hq.1, hq.2⟩
  have hGc : ContinuousOn G unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run _).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun u hu => affine_mem hp hq1 hu
  have e : X.part p q = Curve.ofFun G := rfl
  obtain ⟨κ, hm, hc, hI, h0, -, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hGc
  obtain ⟨u0, hu0, rfl⟩ := hs v hv
  have h := part_clock hGc hm hc hI hrun (s1 := 0) ⟨le_rfl, zero_le_one⟩ hu0 hu0.1
  rw [h0] at h
  have hu1 : (q - p) * u0 ≤ q - p := mul_le_of_le_one_right (sub_nonneg.2 hq.1) hu0.2
  have hu2 : 0 ≤ (q - p) * u0 := mul_nonneg (sub_nonneg.2 hq.1) hu0.1
  refine ⟨p, hp, p + (q - p) * u0, ⟨le_add_of_nonneg_right hu2, by linarith [hq.2]⟩, ?_⟩
  rw [e, h]
  refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
  simp only [G]
  congr 1; ring

/-- What the normalized run of a curve keeps from an injective parametrization. -/
theorem ofFun_facts {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      (∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s) ∧ (Curve.ofFun F).Simple ∧
      (Curve.ofFun F).start = F 0 ∧ (Curve.ofFun F).finish = F 1 ∧ (Curve.ofFun F).trace = F '' unitInterval := by
  obtain ⟨φ, hm, hc, hI, h0, h1, hs, hrun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hF
  have hinj : InjOn φ unitInterval := fun a ha b hb e => hFi ha hb (by rw [← hrun a ha, ← hrun b hb, e])
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨φ, fun a ha b hb hab => (hm ha hb hab.le).lt_of_ne fun e => hab.ne (hinj ha hb e), hc, hI, h0, h1, hs,
    hrun, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb e
    obtain ⟨a', ha', rfl⟩ := hs a ha
    obtain ⟨b', hb', rfl⟩ := hs b hb
    rw [hrun _ ha', hrun _ hb'] at e
    rw [hFi ha' hb' e]
  · change (Curve.ofFun F).run 0 = F 0
    have := hrun 0 z; rwa [h0] at this
  · change (Curve.ofFun F).run 1 = F 1
    have := hrun 1 o; rwa [h1] at this
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs', rfl⟩ := hs t ht
      exact ⟨s, hs', (hrun s hs').symm⟩
    · rintro _ ⟨s, hs', rfl⟩
      exact ⟨φ s, hI hs', hrun s hs'⟩

/-- The arcs of a path about its times give arcs of an initial piece about its times. -/
theorem initial_arcs {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ t' ∈ Ico (0 : ℝ) 1, (Curve.ofFun F).run t' = (Curve.ofFun fun s => F (σ * s)).run t ∧ (0 < t → 0 < t') ∧
      (t = 0 → t' = 0) ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ t' → t' < b → b < 1 → ∀ X : Curve,
        ((Curve.ofFun F).part a b).subarc X → ∃ a' b' : ℝ, 0 ≤ a' ∧ t < b' ∧ b' < 1 ∧ (a = 0 → a' = 0) ∧
          (0 < a → 0 < a') ∧ (a < t' → a' < t) ∧ ((Curve.ofFun fun s => F (σ * s)).part a' b').subarc X := by
  have hmul : ∀ s ∈ unitInterval, σ * s ∈ unitInterval := fun s hs =>
    ⟨mul_nonneg hσ.1.le hs.1, mul_le_one₀ hσ.2 hs.1 hs.2⟩
  have hGc : ContinuousOn (fun s => F (σ * s)) unitInterval := hF.comp (continuous_const_mul σ).continuousOn hmul
  have hGi : InjOn (fun s => F (σ * s)) unitInterval := fun a ha b hb e =>
    mul_left_cancel₀ hσ.1.ne' (hFi (hmul a ha) (hmul b hb) e)
  obtain ⟨φ, hm, hc, hI, h0, h1, hs, hrun, -⟩ := ofFun_facts hF hFi
  obtain ⟨ψ, hm', hc', hI', h0', h1', hs', hrun', -⟩ := ofFun_facts hGc hGi
  have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hsI, rfl⟩ := hs' t ⟨ht.1, ht.2.le⟩
  have hs1 : s < 1 := (hm'.lt_iff_lt hsI o).1 (by rw [h1']; exact ht.2)
  have hσs : σ * s < σ := mul_lt_of_lt_one_right hσ.1 hs1
  have hσsI := hmul s hsI
  have ht'1 : φ (σ * s) < 1 := by
    rw [← h1]; exact hm hσsI o (hσs.trans_le hσ.2)
  refine ⟨φ (σ * s), ⟨(hI hσsI).1, ht'1⟩, (hrun _ hσsI).trans (hrun' s hsI).symm, ?_, ?_, ?_⟩
  · intro h
    have : 0 < s := (hm'.lt_iff_lt z hsI).1 (by rw [h0']; exact h)
    rw [← h0]; exact hm z hσsI (mul_pos hσ.1 this)
  · intro h
    have : s = 0 := hm'.injOn hsI z (by rw [h, h0'])
    rw [this, mul_zero, h0]
  intro a b ha hat htb hb X hX
  obtain ⟨s1, hs1I, rfl⟩ := hs a ⟨ha, hat.trans ht'1.le⟩
  obtain ⟨s2, hs2I, rfl⟩ := hs b ⟨(hI hσsI).1.trans htb.le, hb.le⟩
  have h1s : s1 ≤ σ * s := (hm.le_iff_le hs1I hσsI).1 hat
  have h2s : σ * s < s2 := (hm.lt_iff_lt hσsI hs2I).1 htb
  have h21 : s2 < 1 := (hm.lt_iff_lt hs2I o).1 (by rw [h1]; exact hb)
  set β0 : ℝ := min s2 ((σ * s + σ) / 2) with hβ0
  have hβ1 : σ * s < β0 := lt_min h2s (by linarith)
  have hβ2 : β0 ≤ s2 := min_le_left _ _
  have hβ3 : β0 < σ := (min_le_right _ _).trans_lt (by linarith)
  set α : ℝ := s1 / σ with hα
  set β : ℝ := β0 / σ with hβ
  have eα : σ * α = s1 := mul_div_cancel₀ _ hσ.1.ne'
  have eβ : σ * β = β0 := mul_div_cancel₀ _ hσ.1.ne'
  have hα0 : 0 ≤ α := div_nonneg hs1I.1 hσ.1.le
  have hαs : α ≤ s := (div_le_iff₀ hσ.1).2 (by rw [mul_comm]; exact h1s)
  have hsβ : s < β := (lt_div_iff₀ hσ.1).2 (by rw [mul_comm]; exact hβ1)
  have hβ4 : β < 1 := (div_lt_one hσ.1).2 hβ3
  have hαI : α ∈ unitInterval := ⟨hα0, hαs.trans hsI.2⟩
  have hβI : β ∈ unitInterval := ⟨hsI.1.trans hsβ.le, hβ4.le⟩
  refine ⟨ψ α, ψ β, (hI' hαI).1, hm' hsI hβI hsβ, by rw [← h1']; exact hm' hβI o hβ4, ?_, ?_, ?_, ?_⟩
  · intro h
    have : s1 = 0 := hm.injOn hs1I z (by rw [h, h0])
    rw [hα, this, zero_div, h0']
  · intro h
    have : 0 < s1 := (hm.lt_iff_lt z hs1I).1 (by rw [h0]; exact h)
    rw [← h0']; exact hm' z hαI (div_pos this hσ.1)
  · intro h
    have : s1 < σ * s := (hm.lt_iff_lt hs1I hσsI).1 h
    exact hm' hαI hsI ((div_lt_iff₀ hσ.1).2 (by rw [mul_comm]; exact this))
  · have h12 : s1 < s2 := h1s.trans_lt h2s
    have e1 := part_clock hGc hm'.monotoneOn hc' hI' hrun' hαI hβI (hαs.trans hsβ.le)
    have e2 := part_clock hF hm.monotoneOn hc hI hrun hs1I hs2I h12.le
    set H : ℝ → Sph := fun u => F (s1 + (s2 - s1) * u) with hH
    have hHc : ContinuousOn H unitInterval :=
      hF.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        fun u hu => affine_mem hs1I hs2I hu
    obtain ⟨κ, km, kc, kI, k0, -, -, krun⟩ := IGBlueprint.Lib.N11_1FinFin.clock_exists hHc
    set τ : ℝ := (β0 - s1) / (s2 - s1) with hτ
    have hτI : τ ∈ unitInterval :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have e3 := part_clock hHc km kc kI krun (s1 := 0) z hτI hτI.1
    rw [k0] at e3
    have e4 : (Curve.ofFun fun s => F (σ * s)).part (ψ α) (ψ β) = (Curve.ofFun H).part 0 (κ τ) := by
      rw [e1, e3]
      refine IGBlueprint.Lib.N46_1.ofFun_congr fun u _ => ?_
      have eτ : (s2 - s1) * τ = β0 - s1 := mul_div_cancel₀ _ (by linarith : s2 - s1 ≠ 0)
      simp only [H]
      congr 1
      linear_combination (1 - u) * eα + u * eβ - u * eτ
    rw [e4, ← e2]
    obtain ⟨p, hp, q, hq, e⟩ := hX
    rw [← e]
    exact subarc_initial_of X hp hq (kI hτI)

/-- An initial piece of a followed path is followed. -/
theorem follows_initial (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) {F : ℝ → Sph}
    (hF : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) {σ : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hfol : I.follows p h s (Curve.ofFun F)) : I.follows p h s (Curve.ofFun fun u => F (σ * u)) := by
  refine ⟨fun t ht hS => ?_, fun t ht hb => ?_⟩
  · obtain ⟨t', ht', hr, hpos, -, harc⟩ := initial_arcs hF hFi hσ (t := t) ⟨ht.1.le, ht.2⟩
    obtain ⟨c, z, δ, η, ε, a, b, hc, hz, h1, h2, h3, hrest⟩ := hfol.1 t' ⟨hpos ht.1, ht'.2⟩ (by rw [hr]; exact hS)
    obtain ⟨hzV, hUS, ha, hat, htb, hb1, hsub⟩ := hrest
    obtain ⟨a', b', ha'0, htb', hb', -, hapos, halt, hsub'⟩ := harc a b ha.le hat.le htb hb1 _ hsub
    exact ⟨c, z, δ, η, ε, a', b', hc, hz, h1, h2, h3, hzV, hUS, hapos ha, halt hat, htb', hb', hsub'⟩
  · obtain ⟨t', ht', hr, hpos, hzero, harc⟩ := initial_arcs hF hFi hσ (t := t) ht
    obtain ⟨c, ε, y, a, b, h1, h2, h3, hcase, hready, htb, hb1, hsub⟩ := hfol.2 t' ht' (by rw [hr]; exact hb)
    have hat : 0 ≤ a ∧ a ≤ t' := by
      rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩
      · exact ⟨e2.ge, by rw [e1, e2]⟩
      · exact ⟨e1.le, e2.le⟩
    obtain ⟨a', b', ha'0, htb', hb', hazero, hapos, halt, hsub'⟩ := harc a b hat.1 hat.2 htb hb1 _ hsub
    refine ⟨c, ε, y, a', b', h1, h2, h3, ?_, hready, htb', hb', hsub'⟩
    rcases hcase with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · refine Or.inl ⟨?_, hazero e2, e3⟩
      rcases ht.1.eq_or_lt with h0 | h0
      · exact h0.symm
      · exact absurd e1 (hpos h0).ne'
    · exact Or.inr ⟨hapos e1, halt e2, e3⟩


end IGBlueprint.QLines



end
end Part_S4clean

section Part_CutStopModulus
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/

namespace IGBlueprint.QLines

end IGBlueprint.QLines

/-! ### new words -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

/-- `A` is the tip of the radial path `r` up to the time `t`, read back in the strip of `I` (s4's `RefPath` up to a
time instead of up to a level) -/
def RadialArc (I : AnnularCut) (r : Radial) (t : ℝ≥0) (A : Curve) : Prop :=
  0 < t ∧ ∃ Pt : ℝ≥0 → ℂ, ContinuousOn Pt (Icc 0 t) ∧ InjOn Pt (Icc 0 t) ∧
    (∀ u ≤ t, (Pt u).re ∈ Ico 0 I.modulus ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (IGBlueprint.Lib.N23_1.radialCoverTip r.W u).re)) ∧
    (∀ u ≤ t, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (IGBlueprint.Lib.N23_1.radialCoverTip r.W) ∧ A = Curve.ofFun fun s => pt (Pt (s.toNNReal * t))

/-- `J` is the cut of modulus `s` obtained from `I` by growing along the radial path `r` up to the time `t` -/
def CutAt (I : AnnularCut) (s : ℝ) (r : Radial) (t : ℝ≥0) (J : AnnularCut) : Prop :=
  ∃ A : Curve, RadialArc I r t A ∧ J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

/-- `τ` is a stopping time of the radial reference of `I` at which the grown cut has modulus `s` -/
def CutTime (p : PairParameters) (I : AnnularCut) (s : ℝ) (τ : Radial → ℝ≥0) : Prop :=
  RecordStop (radial p.q 0 (refWord p I)) Radial.past τ ∧
    ∀ᵐ r ∂radial p.q 0 (refWord p I), (τ r : ℝ≥0∞) < r.life ∧ ∃ J : AnnularCut, CutAt I s r (τ r) J

/-- **CutStop.** The radial reference reaches every smaller modulus, at a stopping time. -/
def CutStop (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∃ τ : Radial → ℝ≥0, CutTime p I s τ

end IGBlueprint.CutRoute

/-! ### Root of CutStop: the named parts and the proof of the theorem from them -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverTip)

/-- the arc of the lifted line `Pt` up to the time `u` -/
def arcOf (Pt : ℝ≥0 → ℂ) (u : ℝ≥0) : Curve := Curve.ofFun fun s => pt (Pt (s.toNNReal * u))

/-- the part of `CutAt` that speaks of the arc and the new cut only -/
def Grown (I : AnnularCut) (A : Curve) (s : ℝ) (J : AnnularCut) : Prop :=
  J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧
    I.stub.StrictPrefix J.stub ∧ J.stub = I.stub.join (A.map (I.logPoint ∘ value)) ∧ I.grownAlong A J

def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- PART 1: the radial reference read back in the strip up to the level `x` (s4, `ref_line`, with small additions) -/
def LineAt (p : PairParameters) (I : AnnularCut) (x : ℝ) : Prop :=
  IsFiniteMeasure (radial p.q 0 (refWord p I)) ∧
  ∀ᵐ r ∂radial p.q 0 (refWord p I), ∃ T : ℝ≥0, 0 < T ∧ (T : ℝ≥0∞) < r.life ∧ ∃ Pt : ℝ≥0 → ℂ,
    ContinuousOn Pt (Icc 0 T) ∧ InjOn Pt (Icc 0 T) ∧ Pt 0 = (I.driver : ℂ) * Complex.I ∧ (Pt T).re = x ∧
    (∀ u ≤ T, (Pt u).re ∈ Icc 0 x ∧ (0 < (Pt u).re → Pt u ∈ I.openStrip ∧ stubMap I (Pt u) = radialTip r.W u ∧
      refArg I (Pt u) = (radialCoverTip r.W u).re)) ∧
    (∀ u ≤ T, ‖radialTip r.W u‖ < 1 → 0 < (Pt u).re) ∧
    Continuous (radialCoverTip r.W) ∧ Continuous r.W ∧ (∀ u ≤ T, diskGenerated r.W u) ∧
    Driven I (arcOf Pt T)

/-- PART 2: the chart of the strip is continuous, and the value and the argument of the reference ray name one point -/
def StripChart (I : AnnularCut) : Prop :=
  ContinuousOn (stubMap I) I.openStrip ∧ ContinuousOn (refArg I) I.openStrip ∧
    InjOn (fun w => (stubMap I w, refArg I w)) I.openStrip

/-- PART 3: along a driven simple line the modulus of the grown cut falls continuously and strictly -/
def ModulusAlong (I : AnnularCut) : Prop := ∀ A : Curve, LineData I A → Driven I A →
  ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ m 0 = I.modulus ∧
    ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo 0 I.modulus, ((∃ J, Grown I (A.part 0 v) s J) ↔ m v = s)

/-- PART 4: a line which comes near enough to the outer edge passes every modulus -/
def ReachAll (I : AnnularCut) : Prop := ∀ s ∈ Ioo 0 I.modulus, ∃ x ∈ Ioo 0 I.modulus, ∀ A : Curve,
  LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
    ∃ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) s J

/-- PART 5: "`J` is grown along `A` to the modulus `s`" is an analytic relation (res-w7's `GrowthAnalytic`) -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → LineData I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

/-! ### The chart of the strip (PART 2, proved) -/

section StripProof

open Real
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open scoped Topology

/-- the tip clause of `marked`, as `refRay` uses it -/
def TipRead (I : AnnularCut) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ReadsTip I e

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/
theorem ref_strip {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    DifferentiableOn ℂ (stubMap I) (strip I.modulus) ∧ (∀ w ∈ strip I.modulus, stubMap I w ≠ 0) ∧
      (∀ w ∈ strip I.modulus, ‖stubMap I w‖ < 1) ∧
      (∀ w ∈ strip I.modulus, stubMap I (w + (2 * π : ℝ) * Complex.I) = stubMap I w) ∧
      (∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus, stubMap I w = stubMap I w' →
        ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      (∃ r0 < 1, ∀ ζ : ℂ, r0 < ‖ζ‖ → ‖ζ‖ < 1 → ∃ w ∈ strip I.modulus, stubMap I w = ζ) ∧
      (∀ ε > 0, ∃ r < 1, ∀ w ∈ strip I.modulus, ε ≤ w.re → ‖stubMap I w‖ ≤ r) ∧
      (∀ y : ℝ, Tendsto (fun w => ‖stubMap I w‖)
        (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 1)) ∧
      Tendsto (stubMap I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 (cis ((refRay I).w I.time))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have he : (refRay I).generated ∧ I.stub = (refRay I).prefixTo I.time ∧ ReadsTip I (refRay I) :=
    Classical.epsilon_spec ht
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, -, h1⟩ := cut_data hI he.1 he.2.1
  obtain ⟨hGd, hG0, hGlt, hGper, hGinj, hGmod, hGann, hGr⟩ := exterior_read hm hf hF hO hOc hpole hK
    hKne hc h1 (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w)) rfl
  have hV : pole ∉ I.outer.region ∩ (refRay I).domain I.time := fun h => hpole h.1
  obtain ⟨-, hLpt, -, -, -⟩ := logMap_props hF hV
  have heq : EqOn (stubMap I) (fun w => (refRay I).jCoord I.time (logMap I.modulus I.map w))
      (strip I.modulus) := fun w hw => by
    show value ((refRay I).j I.time (I.logPoint w)) =
      value ((refRay I).j I.time (pt (logMap I.modulus I.map w)))
    rw [hLpt w hw]
    rfl
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨hGd.congr heq, fun w hw => by rw [heq hw]; exact hG0 w hw,
    fun w hw => by rw [heq hw]; exact hGlt w hw,
    fun w hw => by rw [heq (hsh hw), heq hw]; exact hGper w hw,
    fun w hw w' hw' h => hGinj w hw w' hw' (by
      have h' := h
      rw [heq hw, heq hw'] at h'
      exact h'), ?_, ?_,
    fun y => (hGmod y).congr' (eventually_nhdsWithin_of_forall fun w hw => by beta_reduce; rw [heq hw]),
    he.2.2⟩
  · obtain ⟨r0, hr0, h⟩ := hGann
    refine ⟨r0, hr0, fun ζ h1 h2 => ?_⟩
    obtain ⟨w, hw, hwz⟩ := h ζ h1 h2
    exact ⟨w, hw, (heq hw).trans hwz⟩
  · intro ε hε
    obtain ⟨r, hr, h⟩ := hGr ε hε
    exact ⟨r, hr, fun w hw hwe => by rw [heq hw]; exact h w hw hwe⟩

/-- The angles of the exterior chart of the stub along the strip. -/
theorem ref_data {I : AnnularCut} (hI : I.marked) (ht : TipRead I) :
    ∃ α : ℝ → ℝ, Continuous α ∧ StrictAnti α ∧ (∀ y, α (y + 2 * π) = α y - 2 * π) ∧
      α I.driver = (refRay I).w I.time ∧ refForce I = α I.force ∧
      (∀ y : ℝ, Tendsto (stubMap I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (cis (α y)))) ∧
      (ContinuousOn (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
        InnerProductSpace.HarmonicOnNhd (refArg I) (strip I.modulus) ∧
        (∀ w ∈ strip I.modulus, refArg I (w + (2 * π : ℝ) * Complex.I) = refArg I w - 2 * π) ∧
        ∀ y : ℝ, Tendsto (refArg I) (𝓝[strip I.modulus] ((y : ℂ) * Complex.I)) (𝓝 (α y))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hFd, h0, hlt, hper, hinj, -, -, hmod, htip⟩ := ref_strip hI ht
  obtain ⟨α, hαc, hαa, hαp, hαd, hαF, haex, ha⟩ := arg_data hm (F := stubMap I) hFd h0 hlt hper
    hinj hmod (driver := I.driver) (wt := (refRay I).w I.time) htip
  have hasp : ContinuousOn (refArg I) (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, ArgOf (refArg I w) (stubMap I w)) ∧
      Tendsto (refArg I) (𝓝[strip I.modulus] ((I.driver : ℂ) * Complex.I))
        (𝓝 ((refRay I).w I.time)) := Classical.epsilon_spec haex
  obtain ⟨hah, hap, hal, -⟩ := ha (refArg I) hasp.1 hasp.2.1 hasp.2.2
  have := neBot_left hm I.force
  exact ⟨α, hαc, hαa, hαp, hαd, (hal I.force).limUnder_eq, hαF, ⟨hasp.1, hasp.2.1, hah, hap, hal⟩⟩


/-- PART 2 is true of every marked cut. -/
theorem stripChart_marked (I : AnnularCut) (hI : I.marked) : StripChart I := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  obtain ⟨hd, -, -, -, hinj, -, -, -, -⟩ := ref_strip hI ht
  obtain ⟨-, -, -, -, -, -, -, ⟨hac, -, -, hap, -⟩⟩ := ref_data hI ht
  refine ⟨hd.continuousOn, hac, fun w hw w' hw' h => ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain ⟨j, hj⟩ := hinj w hw w' hw' h1
  have hmem : ∀ (w : ℂ), w ∈ I.openStrip → ∀ k : ℤ, w + (k * (2 * π) : ℝ) * Complex.I ∈ I.openStrip := by
    intro w hw k
    have e : (w + (k * (2 * π) : ℝ) * Complex.I).re = w.re := by simp
    show (w + (k * (2 * π) : ℝ) * Complex.I).re ∈ Ioo 0 I.modulus
    rw [e]; exact hw
  have hper : ∀ k : ℤ, refArg I (w + (k * (2 * π) : ℝ) * Complex.I) = refArg I w - k * (2 * π) := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have e : w + ((((n : ℤ) + 1 : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I
          = (w + ((((n : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by
        push_cast; ring
      rw [e, hap _ (hmem w hw _), ih]
      push_cast; ring
    | pred n ih =>
      have e : (w + ((((-(n : ℤ) - 1 : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I
          = w + ((((-(n : ℤ) : ℤ)) : ℝ) * (2 * π) : ℝ) * Complex.I := by
        push_cast; ring
      have h' := hap _ (hmem w hw (-(n : ℤ) - 1))
      rw [e, ih] at h'
      push_cast at h' ⊢
      linarith
  have h3 : refArg I w - j * (2 * π) = refArg I w := by
    rw [← hper j, ← hj]; exact h2.symm
  have h4 : (j : ℝ) * (2 * π) = 0 := by linarith
  rw [hj, h4]; simp

end StripProof

/-! ### Arcs of an injective lifted line -/

lemma arc_facts {Pt : ℝ≥0 → ℂ} {T u : ℝ≥0} (hc : ContinuousOn Pt (Icc 0 T)) (hinj : InjOn Pt (Icc 0 T))
    (hu : 0 < u) (huT : u ≤ T) :
    (arcOf Pt u).Simple ∧ (arcOf Pt u).start = pt (Pt 0) ∧ (arcOf Pt u).finish = pt (Pt u) ∧
      (arcOf Pt u).trace = (fun w => pt (Pt w)) '' Icc 0 u ∧
      ∃ c : ℝ → ℝ≥0, (∀ w ∈ Ioo (0 : ℝ) 1, c w ∈ Ioo 0 u ∧ (arcOf Pt u).part 0 w = arcOf Pt (c w)) ∧
        StrictMonoOn c (Ioo 0 1) ∧ ∀ u' ∈ Ioo 0 u, ∃ w ∈ Ioo (0 : ℝ) 1, c w = u' := by
  have hmaps : MapsTo (fun v : ℝ => v.toNNReal * u) unitInterval (Icc 0 T) := fun v hv => by
    refine ⟨zero_le, le_trans ?_ huT⟩
    exact mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)
  set g : ℝ → Sph := fun v => pt (Pt (v.toNNReal * u)) with hg
  have hgc : ContinuousOn g unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (hc.comp (continuous_real_toNNReal.mul continuous_const).continuousOn hmaps)
  have hgi : InjOn g unitInterval := by
    intro a ha b hb h
    have h1 : a.toNNReal * u = b.toNNReal * u := hinj (hmaps ha) (hmaps hb) (OnePoint.coe_injective h)
    have h2 := mul_right_cancel₀ hu.ne' h1
    have h3 := congrArg (fun z : ℝ≥0 => (z : ℝ)) h2
    simpa [Real.coe_toNNReal a ha.1, Real.coe_toNNReal b hb.1] using h3
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N27_5.run_param hgc hgi
  have harc : arcOf Pt u = Curve.ofFun g := rfl
  have hφ0 : φ 0 = 0 := by
    refine le_antisymm ?_ unitInterval.nonneg'
    have h := φ.monotone (unitInterval.nonneg' (t := φ.symm 0))
    rwa [φ.apply_symm_apply] at h
  have hφ1 : φ 1 = 1 := by
    refine le_antisymm unitInterval.le_one' ?_
    have h := φ.monotone (unitInterval.le_one' (t := φ.symm 1))
    rwa [φ.apply_symm_apply] at h
  have hrun : ∀ t : unitInterval, (arcOf Pt u).run t = g (φ t) := fun t => by rw [harc]; exact hφ t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb h
    rw [hrun ⟨a, ha⟩, hrun ⟨b, hb⟩] at h
    have h1 := hgi (φ ⟨a, ha⟩).2 (φ ⟨b, hb⟩).2 h
    exact congrArg Subtype.val (φ.injective (Subtype.ext h1))
  · have h := hrun 0
    rw [hφ0] at h
    simpa [Curve.start, hg] using h
  · have h := hrun 1
    rw [hφ1] at h
    simpa [Curve.finish, hg] using h
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [hrun ⟨t, ht⟩]
      set a : ℝ := (φ ⟨t, ht⟩ : ℝ) with ha
      have haI : a ∈ unitInterval := (φ ⟨t, ht⟩).2
      exact ⟨a.toNNReal * u, ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 haI.2)⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have hwu : ((w / u : ℝ≥0) : ℝ) ∈ unitInterval :=
        ⟨NNReal.coe_nonneg _, by exact_mod_cast div_le_one_of_le₀ hw.2 zero_le⟩
      set t := φ.symm ⟨_, hwu⟩ with ht
      refine ⟨(t : ℝ), t.2, ?_⟩
      rw [hrun t, ht, φ.apply_symm_apply]
      simp only [hg, Real.toNNReal_coe]
      rw [div_mul_cancel₀ w hu.ne']
  · set c : ℝ → ℝ≥0 := fun w => (φ (projIcc 0 1 zero_le_one w) : ℝ).toNNReal * u with hcdef
    have hcw : ∀ w (hw : w ∈ Ioo (0 : ℝ) 1), c w = (φ ⟨w, Ioo_subset_Icc_self hw⟩ : ℝ).toNNReal * u := by
      intro w hw
      simp only [hcdef]
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hw)]
    have hpos : ∀ w (hw : w ∈ Ioo (0 : ℝ) 1), (φ ⟨w, Ioo_subset_Icc_self hw⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      intro w hw
      have h0 : (0 : unitInterval) < ⟨w, Ioo_subset_Icc_self hw⟩ := hw.1
      have h1 : (⟨w, Ioo_subset_Icc_self hw⟩ : unitInterval) < 1 := hw.2
      have h0' := φ.strictMono h0
      have h1' := φ.strictMono h1
      rw [hφ0] at h0'
      rw [hφ1] at h1'
      exact ⟨h0', h1'⟩
    refine ⟨c, fun w hw => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hcw w hw]
      have h := hpos w hw
      refine ⟨mul_pos (Real.toNNReal_pos.2 h.1) hu, ?_⟩
      exact mul_lt_of_lt_one_left hu (Real.toNNReal_lt_one.2 h.2)
    · have hrs : (0 : unitInterval) < ⟨w, Ioo_subset_Icc_self hw⟩ := hw.1
      have h := IGBlueprint.Lib.N27_5.part_ofFun_param hgc hφ hrs
      rw [harc]
      refine h.trans (IGBlueprint.Lib.N1_2.ofFun_congr fun t ht => ?_)
      have h0 : ((φ 0 : unitInterval) : ℝ) = 0 := by rw [hφ0]; rfl
      simp only [hg, h0, zero_add, sub_zero]
      rw [hcw w hw, Real.toNNReal_mul (hpos w hw).1.le]
      congr 2
      ring
    · intro a ha b hb hab
      rw [hcw a ha, hcw b hb]
      have h : φ ⟨a, Ioo_subset_Icc_self ha⟩ < φ ⟨b, Ioo_subset_Icc_self hb⟩ := φ.strictMono hab
      exact mul_lt_mul_of_pos_right ((Real.toNNReal_lt_toNNReal_iff (hpos b hb).1).2 h) hu
    · intro u' hu'
      have hv : ((u' / u : ℝ≥0) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨by exact_mod_cast div_pos hu'.1 hu, ?_⟩
        exact_mod_cast (div_lt_one hu).2 hu'.2
      set t := φ.symm ⟨_, Ioo_subset_Icc_self hv⟩ with ht
      have ht0 : (0 : unitInterval) < t := by
        have h : φ 0 < φ t := by
          rw [hφ0, ht, φ.apply_symm_apply]
          exact hv.1
        exact φ.lt_iff_lt.1 h
      have ht1 : t < 1 := by
        have h : φ t < φ 1 := by
          rw [hφ1, ht, φ.apply_symm_apply]
          exact hv.2
        exact φ.lt_iff_lt.1 h
      have htm : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨ht0, ht1⟩
      refine ⟨t, htm, ?_⟩
      rw [hcw _ htm]
      have e : (⟨(t : ℝ), Ioo_subset_Icc_self htm⟩ : unitInterval) = t := Subtype.ext rfl
      rw [e, ht, φ.apply_symm_apply]
      simp only [Real.toNNReal_coe]
      rw [div_mul_cancel₀ u' hu.ne']

/-! ### The tip is inside the disk at a dense set of times -/

lemma tip_dense {W : Angle} {a b : ℝ≥0} (hab : a < b) (hgen : ∀ u ≤ b, diskGenerated W u)
    (hc : ContinuousOn (radialTip W) (Icc 0 b)) : ∃ u ∈ Ioo a b, ‖radialTip W u‖ < 1 := by
  by_contra h
  push Not at h
  have hb : 1 ≤ ‖radialTip W b‖ := by
    have hsub : Ioo a b ⊆ Icc 0 b := fun u hu => ⟨zero_le, hu.2.le⟩
    have hmem : b ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact right_mem_Icc.2 hab.le
    have hcw : ContinuousWithinAt (fun u => ‖radialTip W u‖) (Ioo a b) b :=
      ((hc b ⟨zero_le, le_rfl⟩).mono hsub).norm
    have : (𝓝[Ioo a b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun u hu => h u hu)
  have himg : D \ radialTip W '' Icc 0 b = D \ radialTip W '' Icc 0 a := by
    ext z
    refine and_congr_right fun hz => not_congr ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, ⟨hu.1, ?_⟩, rfl⟩
      by_contra hau
      rw [not_le] at hau
      have h1 : 1 ≤ ‖radialTip W u‖ := by
        rcases hu.2.lt_or_eq with h2 | h2
        · exact h u ⟨hau, h2⟩
        · rw [h2]; exact hb
      have h3 : ‖radialTip W u‖ < 1 := by simpa [D] using hz
      exact absurd h1 (not_le.2 h3)
    · exact fun hz' => image_mono (Icc_subset_Icc_right hab.le) hz'
  have e : radialDomain W b = radialDomain W a := by
    rw [(hgen b le_rfl).2.2.2.2.2, (hgen a hab.le).2.2.2.2.2, himg]
  exact IGBlueprint.Lib.N36_3.radialDomain_ne (hgen a hab.le) (hgen b le_rfl) hab e

lemma Icc_subset_closure_of_dense {P : ℝ≥0 → Prop} {t : ℝ≥0} (ht : 0 < t)
    (h : ∀ a b : ℝ≥0, a < b → b ≤ t → ∃ u ∈ Ioo a b, P u) : Icc 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ P u} := by
  have h1 : Ioo 0 t ⊆ closure {u | u ∈ Icc 0 t ∧ P u} := by
    intro y hy
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨c, hc, hcV⟩ := exists_Ico_subset_of_mem_nhds hV ⟨t, hy.2⟩
    obtain ⟨u, hu, hPu⟩ := h y (min c t) (lt_min hc hy.2) (min_le_right _ _)
    exact ⟨u, hcV ⟨hu.1.le, hu.2.trans_le (min_le_left _ _)⟩,
      ⟨zero_le, hu.2.le.trans (min_le_right _ _)⟩, hPu⟩
  calc Icc 0 t = closure (Ioo 0 t) := (closure_Ioo ht.ne).symm
    _ ⊆ _ := closure_minimal h1 isClosed_closure

/-! ### The driver up to a time, read from its rational values -/

def extW (z : ℚ≥0 → ℝ) (v : ℝ≥0) : ℝ := liminf (fun n : ℕ => z ((⌊(v : ℝ) * n⌋₊ : ℚ≥0) / n)) atTop

lemma measurable_extW : Measurable extW :=
  Measurable.of_eval fun _ => Measurable.liminf fun _ => measurable_pi_apply _

lemma extW_eq {W : ℝ≥0 → ℝ} (hW : Continuous W) (t : ℝ≥0) :
    extW (fun q => W (min t q)) = fun v => W (min t v) := by
  funext v
  have h : Tendsto (fun n : ℕ => (((⌊(v : ℝ) * n⌋₊ : ℚ≥0) / n : ℚ≥0) : ℝ≥0)) atTop (𝓝 v) := by
    rw [← NNReal.tendsto_coe]
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) v.coe_nonneg).comp tendsto_natCast_atTop_atTop
    refine h1.congr fun n => ?_
    simp
  exact Tendsto.liminf_eq (((hW.comp (continuous_const.min continuous_id)).tendsto v).comp h)

/-! ### The arc as a continuous map, and the rational parameters -/

abbrev Ipar := unitInterval

def curveOf (g : C(Ipar, ℂ)) : Curve :=
  Curve.ofRaw ((⟨fun z => pt z, OnePoint.continuous_coe⟩ : C(ℂ, Sph)).comp g)

attribute [-instance] IGBlueprint.curveTopology in
lemma measurable_ofRaw16 : Measurable (Curve.ofRaw : RawCurve → Curve) := by
  let _ : MetricSpace Sph := IGBlueprint.Lib.CurveBorel.sphMetric
  borelize RawCurve
  exact IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable

lemma measurable_curveOf : Measurable curveOf := by
  exact measurable_ofRaw16.comp (ContinuousMap.continuous_postcomp _).measurable

lemma curveOf_eq_arcOf {Pt : ℝ≥0 → ℂ} {u : ℝ≥0} {g : C(Ipar, ℂ)}
    (hg : ∀ s : Ipar, g s = Pt ((s : ℝ).toNNReal * u)) : curveOf g = arcOf Pt u := by
  set G : RawCurve := (⟨fun z => pt z, OnePoint.continuous_coe⟩ : C(ℂ, Sph)).comp g with hG
  have h1 : ∀ s : Ipar, G s = pt (Pt ((s : ℝ).toNNReal * u)) := fun s => by
    rw [hG]; exact congrArg (fun z => pt z) (hg s)
  have h2 := Classical.epsilon_spec (p := fun q : RawCurve => ∀ s : Ipar, q s = pt (Pt ((s : ℝ).toNNReal * u)))
    ⟨G, h1⟩
  unfold curveOf arcOf Curve.ofFun
  rw [← hG]
  congr 1
  ext s
  rw [h2 s, h1 s]

abbrev QPar := {s : ℚ // (s : ℝ) ∈ unitInterval}

def qpar (s : QPar) : Ipar := ⟨(s.1 : ℝ), s.2⟩

lemma dense_qpar : DenseRange qpar := by
  refine Metric.denseRange_iff.2 fun x e he => ?_
  have h : max 0 ((x : ℝ) - e) < min 1 ((x : ℝ) + e) := by
    refine max_lt (lt_min zero_lt_one ?_) (lt_min ?_ ?_)
    · linarith [x.2.1]
    · linarith [x.2.2]
    · linarith
  obtain ⟨s, h1, h2⟩ := exists_rat_btwn h
  have hs : (s : ℝ) ∈ unitInterval :=
    ⟨(le_max_left _ _).trans h1.le, h2.le.trans (min_le_left _ _)⟩
  refine ⟨⟨s, hs⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
  have h3 := (le_max_right _ _).trans_lt h1
  have h4 := h2.trans_le (min_le_right _ _)
  change (x : ℝ) - s < e ∧ (s : ℝ) - x < e
  constructor <;> linarith

/-! ### The theorem from the parts -/

theorem cutStop_of_parts (p : PairParameters) [StandardBorelSpace AnnularCut]
    (hL : ∀ I : AnnularCut, I.marked → I.separated → ∀ x ∈ Ioo 0 I.modulus, LineAt p I x)
    (hM : ∀ I : AnnularCut, I.marked → I.separated → ModulusAlong I)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I)
    (hA : GrowthAnalytic) : CutStop p := by
  intro I hI hsep s hs
  have hmod : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨x, hx, hreach⟩ := hR I hI hsep s hs
  obtain ⟨hfin, hline⟩ := hL I hI hsep x hx
  obtain ⟨Y, mY, sY, Q, hQm, hQ⟩ := hA
  set μ := radial p.q 0 (refWord p I) with hμ
  obtain ⟨hSm1, hSm2, hSinj⟩ := stripChart_marked I hI
  have hopen : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  set Φ1 : ℂ → ℂ := I.openStrip.piecewise (stubMap I) 0 with hΦ1
  set Φ2 : ℂ → ℝ := I.openStrip.piecewise (refArg I) 0 with hΦ2
  have hΦ1m : Measurable Φ1 := hSm1.measurable_piecewise continuousOn_const hopen.measurableSet
  have hΦ2m : Measurable Φ2 := hSm2.measurable_piecewise continuousOn_const hopen.measurableSet
  set τ : Radial → ℝ≥0 := fun r => sInf {t | ∃ J, CutAt I s r t J} with hτ
  set sn : ℕ → ℝ := fun n => s + (I.modulus - s) / (n + 2) with hsn
  have hsnI : ∀ n, sn n ∈ Ioo s I.modulus := by
    intro n
    have h0 : 0 < I.modulus - s := sub_pos.2 hs.2
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    have h3 := div_lt_self h0 h2
    have h4 : 0 < (I.modulus - s) / ((n : ℝ) + 2) := div_pos h0 (by linarith)
    exact ⟨by simp only [hsn]; linarith, by simp only [hsn]; linarith⟩
  have hsn0 : ∀ n, sn n ∈ Ioo 0 I.modulus := fun n => ⟨hs.1.trans (hsnI n).1, (hsnI n).2⟩
  let S : ℕ → ℚ≥0 → Set ((ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y) := fun n q =>
    {w | w.2.2.1 0 = (w.1 0 : ℂ) ∧ (∀ s : QPar,
        Complex.exp (Complex.I * w.2.2.1 (qpar s)) =
          IGBlueprint.Lib.N20_1T.tipM (((s.1 : ℝ)).toNNReal * (q : ℝ≥0)) (extW w.1) ∧
        (0 < (w.2.2.1 (qpar s)).im → w.2.1 (qpar s) ∈ I.openStrip ∧
          Φ1 (w.2.1 (qpar s)) = Complex.exp (Complex.I * w.2.2.1 (qpar s)) ∧
          Φ2 (w.2.1 (qpar s)) = (w.2.2.1 (qpar s)).re)) ∧
      (curveOf w.2.1).finish ∈ I.strip ∧ ((((I, sn n), curveOf w.2.1), w.2.2.2.1), w.2.2.2.2) ∈ Q}
  let E : ℕ → ℚ≥0 → Set (ℚ≥0 → ℝ) := fun n q => Prod.fst '' S n q
  let G : ℝ≥0 → Set (ℚ≥0 → ℝ) := fun t =>
    ⋂ n : ℕ, ⋃ q : ℚ≥0, ⋃ (_ : 0 < q ∧ (q : ℝ≥0) ≤ t), E n q
  let X : ℝ≥0 → Radial → (ℚ≥0 → ℝ) := fun t r q' => r.W (min t q')
  have key : ∀ᵐ r ∂μ, ((τ r : ℝ≥0∞) < r.life ∧ ∃ J, CutAt I s r (τ r) J) ∧
      0 < τ r ∧ ∀ t : ℝ≥0, 0 < t → (τ r ≤ t ↔ X t r ∈ G t) := by
    filter_upwards [hline] with r hr
    obtain ⟨T, hT0, hlife, Pt, hc, hinj, h0, hTx, hPu, hcov, hcont, hWc, hgen, hdriven⟩ := hr
    have hexp : ∀ u ≤ T, Complex.exp (Complex.I * radialCoverTip r.W u) = radialTip r.W u := fun u hu =>
      IGBlueprint.Lib.N23_1.radialCoverTip_exp hWc (hgen u hu)
    have htipc : ContinuousOn (radialTip r.W) (Icc 0 T) :=
      ((Complex.continuous_exp.comp (continuous_const.mul hcont)).continuousOn).congr
        fun u hu => (hexp u hu.2).symm
    have hdense : ∀ a b : ℝ≥0, a < b → b ≤ T → ∃ u ∈ Ioo a b, ‖radialTip r.W u‖ < 1 := fun a b hab hb =>
      tip_dense hab (fun u hu => hgen u (hu.trans hb)) (htipc.mono (Icc_subset_Icc_right hb))
    have hlevel : ∀ u ∈ Ioc 0 T, ∀ z ∈ (arcOf Pt u).trace, (value z).re ≤ x := by
      intro u hu z hz
      rw [(arc_facts hc hinj hu.1 hu.2).2.2.2.1] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact (hPu w (hw.2.trans hu.2)).1.2
    have hrad : ∀ u ∈ Ioc 0 T, RadialArc I r u (arcOf Pt u) := by
      intro u hu
      have hsub : Icc 0 u ⊆ Icc 0 T := Icc_subset_Icc_right hu.2
      refine ⟨hu.1, Pt, hc.mono hsub, hinj.mono hsub, fun w hw => ?_, fun w hw => hcov w (hw.trans hu.2),
        hcont, rfl⟩
      have h := hPu w (hw.trans hu.2)
      exact ⟨⟨h.1.1, h.1.2.trans_lt hx.2⟩, h.2⟩
    have hLD : ∀ u ∈ Ioc 0 T, 0 < (Pt u).re → LineData I (arcOf Pt u) := by
      intro u hu hpos
      obtain ⟨hsim, hstart, hfinish, htrace, -⟩ := arc_facts hc hinj hu.1 hu.2
      refine ⟨hsim, ?_, ?_, ?_⟩
      · rw [hstart, h0]; rfl
      · rw [hfinish]
        exact ⟨Pt u, ⟨hpos, (hPu u hu.2).1.2.trans_lt hx.2⟩, rfl⟩
      · rw [htrace]
        rintro z ⟨w, hw, rfl⟩
        have h := (hPu w (hw.2.trans hu.2)).1
        rcases h.1.lt_or_eq with h' | h'
        · exact Or.inl ⟨Pt w, ⟨h', h.2.trans_lt hx.2⟩, rfl⟩
        · exact Or.inr ⟨Pt w, h'.symm, rfl⟩
    have hTm : T ∈ Ioc 0 T := ⟨hT0, le_rfl⟩
    have hTpos : 0 < (Pt T).re := by rw [hTx]; exact hx.1
    set A := arcOf Pt T with hAdef
    obtain ⟨-, -, hAfin, -, c, hcp, hcm, hcs⟩ := arc_facts hc hinj hT0 le_rfl
    have hALD : LineData I A := hLD T hTm hTpos
    have hADr : Driven I A := hdriven
    have hAreach : ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re := by
      refine ⟨1, unitInterval.one_mem, ?_⟩
      have e : A.run 1 = pt (Pt T) := hAfin
      rw [e]
      exact hTx.ge
    obtain ⟨vs, hvs, J, hJ⟩ := hreach A hALD hADr hAreach
    obtain ⟨m, hmc, hma, hm0, hmiff⟩ := hM I hI hsep A hALD hADr
    have hmvs : m vs = s := (hmiff vs hvs s hs).1 ⟨J, hJ⟩
    have hcIoc : ∀ v ∈ Ioo (0 : ℝ) 1, c v ∈ Ioc 0 T := fun v hv => ⟨(hcp v hv).1.1, (hcp v hv).1.2.le⟩
    have hcT : ∀ v ∈ Ioo (0 : ℝ) 1, c v < T := fun v hv => (hcp v hv).1.2
    have huniq : ∀ t ≤ T, ∀ A' : Curve, RadialArc I r t A' → A' = arcOf Pt t := by
      rintro t htT A' ⟨ht0, Pt', hc', -, hP', hcov', -, rfl⟩
      have heq : EqOn Pt' Pt (Icc 0 t) := by
        have h1 : EqOn Pt' Pt {u | u ∈ Icc 0 t ∧ ‖radialTip r.W u‖ < 1} := by
          rintro u ⟨hu, hin⟩
          have huT := hu.2.trans htT
          have a1 := (hP' u hu.2).2 (hcov' u hu.2 hin)
          have a2 := (hPu u huT).2 (hcov u huT hin)
          exact hSinj a1.1 a2.1 (Prod.ext (a1.2.1.trans a2.2.1.symm) (a1.2.2.trans a2.2.2.symm))
        exact h1.of_subset_closure hc' (hc.mono (Icc_subset_Icc_right htT)) (fun u hu => hu.1)
          (Icc_subset_closure_of_dense ht0 fun a b hab hb => hdense a b hab (hb.trans htT))
      refine IGBlueprint.Lib.N1_2.ofFun_congr fun v hv => ?_
      exact congrArg (fun z => pt z) (heq ⟨zero_le, mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hv.2)⟩)
    have hcut : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo 0 I.modulus, ((∃ J, CutAt I s' r (c v) J) ↔ m v = s') := by
      intro v hv s' hs'
      rw [← hmiff v hv s' hs', (hcp v hv).2]
      constructor
      · rintro ⟨J', A', hA', h⟩
        have e := huniq (c v) (hcT v hv).le A' hA'
        rw [e] at h
        exact ⟨J', h⟩
      · rintro ⟨J', h⟩
        exact ⟨J', _, hrad _ (hcIoc v hv), h⟩
    have hIoo : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hτr : τ r = c vs := by
      refine IsLeast.csInf_eq ⟨(hcut vs hvs s hs).2 hmvs, ?_⟩
      intro t ht
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨J', hJ'⟩ := ht
      have htpos : 0 < t := by
        obtain ⟨A', hA', -⟩ := hJ'
        exact hA'.1
      obtain ⟨v, hv, rfl⟩ := hcs t ⟨htpos, hlt.trans (hcT vs hvs)⟩
      have h1 : m v = s := (hcut v hv s hs).1 ⟨J', hJ'⟩
      have h2 : v < vs := (hcm.lt_iff_lt hv hvs).1 hlt
      have h3 := hma (hIoo hv) (hIoo hvs) h2
      rw [h1, hmvs] at h3
      exact lt_irrefl _ h3
    have hreadW : ∀ t u : ℝ≥0, u ≤ t → u ≤ T →
        IGBlueprint.Lib.N20_1T.tipM u (extW (X t r)) = radialTip r.W u := by
      intro t u hut huT
      have e : extW (X t r) = fun v => r.W (min t v) := extW_eq hWc t
      have heq : EqOn r.W (fun v => r.W (min t v)) (Iic u) := fun v hv => by
        change r.W v = r.W (min t v)
        rw [min_eq_right (le_trans (mem_Iic.1 hv) hut)]
      have hc' : Continuous fun v => r.W (min t v) := hWc.comp (continuous_const.min continuous_id)
      rw [e, IGBlueprint.Lib.N20_1T.tipM_eq (g := fun v => r.W (min t v)) hc'
        (IGBlueprint.Lib.N27_1.DiskCongr.diskGenerated_congr heq (hgen u huT))]
      exact (IGBlueprint.Lib.N27_1.DiskCongr.radialTip_congr heq le_rfl).symm
    have hX0 : ∀ t, X t r 0 = r.W 0 := fun t => by simp [X]
    have hcov0 : radialCoverTip r.W 0 = (r.W 0 : ℂ) :=
      IGBlueprint.Lib.N23_1.radialCoverTip_zero hWc (hgen 0 zero_le)
    have hsq : ∀ (q : ℚ≥0) (s : Ipar), (s : ℝ).toNNReal * (q : ℝ≥0) ≤ q := fun q s =>
      mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 s.2.2)
    have hsqc : ∀ q : ℚ≥0, Continuous fun s : Ipar => (s : ℝ).toNNReal * (q : ℝ≥0) := fun q =>
      (continuous_real_toNNReal.comp continuous_subtype_val).mul continuous_const
    have hwit : ∀ t : ℝ≥0, ∀ q : ℚ≥0, 0 < (q : ℝ≥0) → (q : ℝ≥0) ≤ t → (q : ℝ≥0) < T → ∀ n J y,
        (arcOf Pt q).finish ∈ I.strip →
        ((((I, sn n), arcOf Pt q), J), y) ∈ Q → X t r ∈ E n q := by
      intro t q hq0 hqt hqT n J y hfinw hQw
      set g : C(Ipar, ℂ) := ⟨fun s : Ipar => Pt ((s : ℝ).toNNReal * (q : ℝ≥0)), hc.comp_continuous (hsqc q)
          (fun s => ⟨zero_le, (hsq q s).trans hqT.le⟩)⟩ with hg
      set l : C(Ipar, ℂ) := ⟨fun s : Ipar => radialCoverTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)),
        hcont.comp (hsqc q)⟩ with hl
      have hgq : curveOf g = arcOf Pt q := curveOf_eq_arcOf fun s => rfl
      refine ⟨(X t r, g, l, J, y), ⟨?_, fun s => ?_, (by change (curveOf g).finish ∈ I.strip; rw [hgq]; exact hfinw), ?_⟩, rfl⟩
      · change radialCoverTip r.W (((0 : Ipar) : ℝ).toNNReal * (q : ℝ≥0)) = (X t r 0 : ℂ)
        rw [hX0, ← hcov0]
        simp
      · have hu := hsq q (qpar s)
        have huT : (s.1 : ℝ).toNNReal * (q : ℝ≥0) ≤ T := hu.trans hqT.le
        refine ⟨?_, fun him => ?_⟩
        · exact (hexp _ huT).trans (hreadW t _ (hu.trans hqt) huT).symm
        · have hin : ‖radialTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))‖ < 1 := by
            rw [← hexp _ huT, Complex.norm_exp, Real.exp_lt_one_iff]
            change 0 < (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).im at him
            simpa using him
          have h := (hPu _ huT).2 (hcov _ huT hin)
          refine ⟨h.1, ?_, ?_⟩
          · change Φ1 (Pt ((s.1 : ℝ).toNNReal * (q : ℝ≥0))) =
              Complex.exp (Complex.I * radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0)))
            rw [hΦ1, Set.piecewise_eq_of_mem _ _ _ h.1, h.2.1, hexp _ huT]
          · change Φ2 (Pt ((s.1 : ℝ).toNNReal * (q : ℝ≥0))) =
              (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).re
            rw [hΦ2, Set.piecewise_eq_of_mem _ _ _ h.1, h.2.2]
      · change ((((I, sn n), curveOf g), J), y) ∈ Q
        rw [hgq]
        exact hQw
    have hread : ∀ t : ℝ≥0, ∀ q : ℚ≥0, 0 < (q : ℝ≥0) → (q : ℝ≥0) ≤ t → (q : ℝ≥0) < T → ∀ n,
        X t r ∈ E n q → (arcOf Pt q).finish ∈ I.strip ∧ ∃ J y, ((((I, sn n), arcOf Pt q), J), y) ∈ Q := by
      rintro t q hq0 hqt hqT n ⟨⟨z, g, l, J, y⟩, ⟨hl0, hls, hfinw, hQw⟩, hz⟩
      change z = X t r at hz
      subst hz
      change l 0 = (X t r 0 : ℂ) at hl0
      set l2 : C(Ipar, ℂ) := ⟨fun s : Ipar => radialCoverTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)),
        hcont.comp (hsqc q)⟩ with hl2
      have huT : ∀ s : Ipar, (s : ℝ).toNNReal * (q : ℝ≥0) ≤ T := fun s => (hsq q s).trans hqT.le
      have hle : (fun s : Ipar => Complex.exp (Complex.I * l s)) =
          fun s => Complex.exp (Complex.I * l2 s) := by
        refine dense_qpar.equalizer (Complex.continuous_exp.comp (continuous_const.mul l.continuous))
          (Complex.continuous_exp.comp (continuous_const.mul l2.continuous)) (funext fun s => ?_)
        have h1 : Complex.exp (Complex.I * l (qpar s)) =
            IGBlueprint.Lib.N20_1T.tipM ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) (extW (X t r)) := (hls s).1
        change Complex.exp (Complex.I * l (qpar s)) = Complex.exp (Complex.I * l2 (qpar s))
        rw [h1, hreadW t ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) ((hsq q (qpar s)).trans hqt) (huT (qpar s))]
        exact (hexp _ (huT (qpar s))).symm
      have hdiff : ∀ s : Ipar, ∃ k : ℤ, l s - l2 s = ((k * (2 * π) : ℝ) : ℂ) := by
        intro s
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrFun hle s)
        refine ⟨k, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
        rw [mul_sub, hk]
        push_cast
        ring
      have hll : ∀ s : Ipar, l s = l2 s := by
        set d : Ipar → ℝ := fun s => (l s - l2 s).re / (2 * π) with hd
        have h2π : (0 : ℝ) < 2 * π := by positivity
        have hdc : Continuous d :=
          (Complex.continuous_re.comp (l.continuous.sub l2.continuous)).div_const _
        have hdk : ∀ s, ∀ k : ℤ, l s - l2 s = ((k * (2 * π) : ℝ) : ℂ) → d s = k := by
          intro s k hk
          simp only [hd, hk, Complex.ofReal_re]
          exact mul_div_cancel_right₀ _ h2π.ne'
        have hd0 : d 0 = 0 := by
          have e : l 0 - l2 0 = 0 := by
            have e2 : l2 0 = (r.W 0 : ℂ) := by
              change radialCoverTip r.W (((0 : Ipar) : ℝ).toNNReal * (q : ℝ≥0)) = (r.W 0 : ℂ)
              rw [← hcov0]
              simp
            rw [e2, hl0, hX0, sub_self]
          change (l 0 - l2 0).re / (2 * π) = 0
          rw [e, Complex.zero_re, zero_div]
        intro s
        obtain ⟨k, hk⟩ := hdiff s
        have hk0 : k = 0 := by
          by_contra hne
          have hds := hdk s k hk
          have hhalf : ∀ v : ℝ, (v = 1 / 2 ∨ v = -(1 / 2)) → v ∈ range d → False := by
            rintro v hv ⟨s', hs'⟩
            obtain ⟨k', hk'⟩ := hdiff s'
            rw [hdk s' k' hk'] at hs'
            have h2 : (2 * k' : ℤ) = 1 ∨ (2 * k' : ℤ) = -1 := by
              rcases hv with hv | hv
              · left
                have : (2 : ℝ) * k' = 1 := by rw [hs', hv]; norm_num
                exact_mod_cast this
              · right
                have : (2 : ℝ) * k' = -1 := by rw [hs', hv]; norm_num
                exact_mod_cast this
            omega
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · have h1 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
            exact hhalf _ (Or.inr rfl) (intermediate_value_univ s 0 hdc
              ⟨by rw [hds]; linarith, by rw [hd0]; norm_num⟩)
          · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
            exact hhalf _ (Or.inl rfl) (intermediate_value_univ 0 s hdc
              ⟨by rw [hd0]; norm_num, by rw [hds]; linarith⟩)
        rw [hk0] at hk
        simpa [sub_eq_zero] using hk
      set Din : Set Ipar := {s | ‖radialTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0))‖ < 1} with hDin
      have hDo : IsOpen Din := by
        have h1 : Continuous fun s : Ipar => radialTip r.W ((s : ℝ).toNNReal * (q : ℝ≥0)) :=
          htipc.comp_continuous (hsqc q) fun s => ⟨zero_le, huT s⟩
        exact isOpen_lt h1.norm continuous_const
      have hDd : Dense Din := by
        refine Metric.dense_iff.2 fun s e he => ?_
        have h : max 0 ((s : ℝ) - e) < min 1 ((s : ℝ) + e) := by
          refine max_lt (lt_min zero_lt_one ?_) (lt_min ?_ ?_)
          · linarith [s.2.1]
          · linarith [s.2.2]
          · linarith
        set a : ℝ := max 0 ((s : ℝ) - e) with ha
        set b : ℝ := min 1 ((s : ℝ) + e) with hb
        have ha0 : 0 ≤ a := le_max_left _ _
        have hb1 : b ≤ 1 := min_le_left _ _
        have hb0 : 0 < b := ha0.trans_lt h
        have hab : a.toNNReal * (q : ℝ≥0) < b.toNNReal * (q : ℝ≥0) :=
          mul_lt_mul_of_pos_right ((Real.toNNReal_lt_toNNReal_iff hb0).2 h) hq0
        obtain ⟨u, hu, hin⟩ := hdense _ _ hab
          ((mul_le_of_le_one_left zero_le (Real.toNNReal_le_one.2 hb1)).trans hqT.le)
        have hqr : (0 : ℝ) < (q : ℝ≥0) := by exact_mod_cast hq0
        set v : ℝ := (u : ℝ) / ((q : ℝ≥0) : ℝ) with hv
        have h1 : a < v := by
          rw [hv, lt_div_iff₀ hqr]
          have := NNReal.coe_lt_coe.2 hu.1
          rwa [NNReal.coe_mul, Real.coe_toNNReal a ha0] at this
        have h2 : v < b := by
          rw [hv, div_lt_iff₀ hqr]
          have := NNReal.coe_lt_coe.2 hu.2
          rwa [NNReal.coe_mul, Real.coe_toNNReal b hb0.le] at this
        have hvI : v ∈ unitInterval := ⟨ha0.trans h1.le, h2.le.trans hb1⟩
        have huv : v.toNNReal * (q : ℝ≥0) = u := by
          apply NNReal.eq
          rw [NNReal.coe_mul, Real.coe_toNNReal v hvI.1, hv, div_mul_cancel₀ _ hqr.ne']
        refine ⟨⟨v, hvI⟩, ?_, ?_⟩
        · have h3 := (le_max_right _ _).trans_lt h1
          have h4 := h2.trans_le (min_le_right _ _)
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
          change v - (s : ℝ) < e ∧ (s : ℝ) - v < e
          constructor <;> linarith
        · change ‖radialTip r.W (v.toNNReal * (q : ℝ≥0))‖ < 1
          rw [huv]
          exact hin
      have hgs : ∀ s : Ipar, g s = Pt ((s : ℝ).toNNReal * (q : ℝ≥0)) := by
        have h1 : EqOn g (fun s : Ipar => Pt ((s : ℝ).toNNReal * (q : ℝ≥0))) (Din ∩ range qpar) := by
          rintro _ ⟨hin, s, rfl⟩
          have hu := huT (qpar s)
          have him : 0 < (l (qpar s)).im := by
            have h2 : ‖radialTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))‖ < 1 := hin
            rw [← hexp ((s.1 : ℝ).toNNReal * (q : ℝ≥0)) hu, Complex.norm_exp, Real.exp_lt_one_iff] at h2
            rw [hll]
            change 0 < (radialCoverTip r.W ((s.1 : ℝ).toNNReal * (q : ℝ≥0))).im
            simpa using h2
          have h3 : 0 < (l (qpar s)).im → g (qpar s) ∈ I.openStrip ∧
              Φ1 (g (qpar s)) = Complex.exp (Complex.I * l (qpar s)) ∧ Φ2 (g (qpar s)) = (l (qpar s)).re := (hls s).2
          obtain ⟨hgS, hg1, hg2⟩ := h3 him
          have a2 := (hPu _ hu).2 (hcov _ hu hin)
          rw [hΦ1, Set.piecewise_eq_of_mem _ _ _ hgS, hll] at hg1
          rw [hΦ2, Set.piecewise_eq_of_mem _ _ _ hgS, hll] at hg2
          refine hSinj hgS a2.1 (Prod.ext ?_ ?_)
          · exact (hg1.trans (hexp _ hu)).trans a2.2.1.symm
          · exact hg2.trans a2.2.2.symm
        have h2 : Dense (Din ∩ range qpar) := by
          rw [inter_comm]
          exact dense_qpar.inter_of_isOpen_right hDd hDo
        intro s
        exact congrFun (Continuous.ext_on h2 g.continuous
          ((hc.comp_continuous (hsqc q) fun s => ⟨zero_le, huT s⟩)) h1) s
      have hgq : curveOf g = arcOf Pt q := curveOf_eq_arcOf hgs
      change (curveOf g).finish ∈ I.strip at hfinw
      change ((((I, sn n), curveOf g), J), y) ∈ Q at hQw
      rw [hgq] at hfinw hQw
      exact ⟨hfinw, J, y, hQw⟩
    refine ⟨⟨?_, ?_⟩, ?_, fun t ht => ?_⟩
    · rw [hτr]
      exact lt_trans (by exact_mod_cast hcT vs hvs) hlife
    · rw [hτr]
      exact (hcut vs hvs s hs).2 hmvs
    · rw [hτr]
      exact (hcp vs hvs).1.1
    rw [hτr]
    constructor
    · intro hle
      refine mem_iInter.2 fun n => ?_
      have hmem : sn n ∈ Ioo (m vs) (m 0) := by
        rw [hmvs, hm0]
        exact hsnI n
      obtain ⟨vn, hvn, hmvn⟩ := intermediate_value_Ioo' hvs.1.le
        (hmc.mono (Icc_subset_Icc_right hvs.2.le)) hmem
      have hvn1 : vn ∈ Ioo (0 : ℝ) 1 := ⟨hvn.1, hvn.2.trans hvs.2⟩
      obtain ⟨q, hq, hqin⟩ : ∃ q : ℚ≥0, (q : ℝ≥0) ∈ Ioo (c vn) (c vs) ∧ ‖radialTip r.W q‖ < 1 := by
        have h1 := hcm hvn1 hvs hvn.2
        obtain ⟨u, hu, hin⟩ := hdense _ _ h1 (hcT vs hvs).le
        have hsub : Ioo (c vn) (c vs) ⊆ Icc 0 T := fun w hw => ⟨zero_le, hw.2.le.trans (hcT vs hvs).le⟩
        have hopen' : IsOpen (Ioo (c vn) (c vs) ∩ (fun w => ‖radialTip r.W w‖) ⁻¹' Iio 1) :=
          ((htipc.mono hsub).norm).isOpen_inter_preimage isOpen_Ioo isOpen_Iio
        have hdq : DenseRange fun q : ℚ≥0 => (q : ℝ≥0) := by
          refine dense_of_exists_between fun a b hab => ?_
          obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hab)
          have hm0 : 0 ≤ m := by exact_mod_cast a.coe_nonneg.trans hm1.le
          have e : (((m.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (m : ℝ) := by
            have h' : ((m.toNNRat : ℚ) : ℝ) = (m : ℝ) := by rw [Rat.coe_toNNRat m hm0]
            change ((m.toNNRat : ℚ≥0) : ℝ) = (m : ℝ)
            exact_mod_cast h'
          refine ⟨((m.toNNRat : ℚ≥0) : ℝ≥0), ⟨_, rfl⟩, ?_, ?_⟩
          · rw [← NNReal.coe_lt_coe, e]; exact hm1
          · rw [← NNReal.coe_lt_coe, e]; exact hm2
        obtain ⟨q, hq⟩ := hdq.exists_mem_open hopen' ⟨u, hu, hin⟩
        exact ⟨q, hq.1, hq.2⟩
      have hqpos : 0 < (q : ℝ≥0) := (hcp vn hvn1).1.1.trans hq.1
      have hqpos' : 0 < q := by exact_mod_cast hqpos
      have hqT : (q : ℝ≥0) < T := hq.2.trans (hcT vs hvs)
      have hqm : (q : ℝ≥0) ∈ Ioc 0 T := ⟨hqpos, hqT.le⟩
      have hqt' : (q : ℝ≥0) ≤ t := hq.2.le.trans hle
      refine mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨hqpos', hqt'⟩, ?_⟩⟩
      have hre : 0 < (Pt q).re := hcov q hqT.le hqin
      have hLDq := hLD _ hqm hre
      obtain ⟨-, -, -, -, cq, hqp, -, hqs⟩ := arc_facts hc hinj hqpos hqT.le
      obtain ⟨w, hw, hcw⟩ := hqs (c vn) ⟨(hcp vn hvn1).1.1, hq.1⟩
      obtain ⟨J', hJ'⟩ := (hmiff vn hvn1 (sn n) (hsn0 n)).2 hmvn
      have hpart : (arcOf Pt q).part 0 w = A.part 0 vn := by
        rw [(hqp w hw).2, hcw, (hcp vn hvn1).2]
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hJ'
      have hgrow : I.growthCut (arcOf Pt q) (sn n) J' :=
        ⟨g1, g2, g3, g4, g5, w, hw, by rw [hpart]; exact g6, by rw [hpart]; exact g7⟩
      obtain ⟨y, hy⟩ := (hQ I J' (sn n) (arcOf Pt q) hI hLDq).1 hgrow
      exact hwit t q hqpos hqt' hqT n J' y hLDq.2.2.1 hy
    · intro hG
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨vt, hvt, hcvt⟩ := hcs t ⟨ht, hlt.trans (hcT vs hvs)⟩
      have hbound : ∀ n, m vt ≤ sn n := by
        intro n
        obtain ⟨q, hq⟩ := mem_iUnion.1 (mem_iInter.1 hG n)
        obtain ⟨⟨hqpos', hqt⟩, hmem⟩ := mem_iUnion.1 hq
        have hqpos : 0 < (q : ℝ≥0) := by exact_mod_cast hqpos'
        have hqT : (q : ℝ≥0) < T := hqt.trans_lt (hlt.trans (hcT vs hvs))
        have hqm : (q : ℝ≥0) ∈ Ioc 0 T := ⟨hqpos, hqT.le⟩
        obtain ⟨hfinq, J', y, hy⟩ := hread t q hqpos hqt hqT n hmem
        have hre : 0 < (Pt q).re := by
          obtain ⟨-, -, hfq, -⟩ := arc_facts hc hinj hqpos hqT.le
          rw [hfq] at hfinq
          obtain ⟨z, hz, e⟩ := hfinq
          rw [← OnePoint.coe_injective e]
          exact hz.1
        have hLDq := hLD _ hqm hre
        have hgrow := (hQ I J' (sn n) (arcOf Pt q) hI hLDq).2 ⟨y, hy⟩
        obtain ⟨g1, g2, g3, g4, g5, w, hw, g6, g7⟩ := hgrow
        obtain ⟨-, -, -, -, cq, hqp, -, -⟩ := arc_facts hc hinj hqpos hqT.le
        have hu' := (hqp w hw).1
        obtain ⟨v', hv', hcv'⟩ := hcs (cq w) ⟨hu'.1, hu'.2.trans hqT⟩
        have hpart : (arcOf Pt q).part 0 w = A.part 0 v' := by
          rw [(hqp w hw).2, ← hcv', (hcp v' hv').2]
        have hmv' : m v' = sn n :=
          (hmiff v' hv' (sn n) (hsn0 n)).1 ⟨J', g1, g2, g3, g4, g5, by rw [← hpart]; exact g6,
            by rw [← hpart]; exact g7⟩
        have hlt' : v' < vt := by
          refine (hcm.lt_iff_lt hv' hvt).1 ?_
          rw [hcv', hcvt]
          exact hu'.2.trans_le hqt
        exact (hma (hIoo hv') (hIoo hvt) hlt').le.trans_eq hmv'
      have hle : m vt ≤ s := by
        by_contra hgt
        rw [not_le] at hgt
        obtain ⟨n, hn⟩ := exists_nat_gt ((I.modulus - s) / (m vt - s))
        have h1 : 0 < m vt - s := sub_pos.2 hgt
        have h2 : (I.modulus - s) / ((n : ℝ) + 2) < m vt - s := by
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ h1] at hn
          nlinarith
        have h3 := hbound n
        simp only [hsn] at h3
        linarith
      have hvv : vs ≤ vt := by
        by_contra h
        rw [not_le] at h
        have h1 := hma (hIoo hvt) (hIoo hvs) h
        rw [hmvs] at h1
        linarith
      have h2 : c vs ≤ c vt := (hcm.le_iff_le hvs hvt).2 hvv
      rw [hcvt] at h2
      exact absurd hlt (not_lt.2 h2)
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    have hW : Measurable fun r : Radial => r.W := by
      have h : Measurable fun r : Radial =>
          (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
        Measurable.of_comap_le le_rfl
      exact measurable_fst.comp h
    exact Measurable.of_eval fun q' => (measurable_pi_apply (min t q')).comp hW
  have hnull : ∀ t, NullMeasurableSet (G t) (μ.map (X t)) := by
    intro t
    have : IsFiniteMeasure (μ.map (X t)) := by
      haveI := hfin
      infer_instance
    refine NullMeasurableSet.iInter fun n => NullMeasurableSet.iUnion fun q =>
      NullMeasurableSet.iUnion fun _ => ?_
    have hbs : BorelSpace Sph := ⟨rfl⟩
    have hPol : PolishSpace C(Ipar, ℂ) := by
      have h1 : SecondCountableTopology C(Ipar, ℂ) := inferInstance
      have h2 : TopologicalSpace.IsCompletelyMetrizableSpace C(Ipar, ℂ) :=
        MetricSpace.toIsCompletelyMetrizableSpace
      exact inferInstance
    have hstrip : MeasurableSet I.strip := by
      refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_).measurableSet
      exact isOpen_Ioo.preimage Complex.continuous_re
    refine IGBlueprint.Lib.N36_3.nullMeasurableSet_of_analytic _ ?_
    have hz : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.1 :=
      measurable_fst
    have hg : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.1 :=
      measurable_fst.comp measurable_snd
    have hl : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have hJ : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hy : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y => w.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hev : ∀ s : Ipar, Measurable fun g : C(Ipar, ℂ) => g s := fun s =>
      (continuous_eval_const s).measurable
    have hSm : MeasurableSet (S n q) := by
      refine MeasurableSet.inter (measurableSet_eq_fun ((hev 0).comp hl)
        (Complex.measurable_ofReal.comp ((measurable_pi_apply 0).comp hz))) ?_
      refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
      · refine measurableSet_setOfPred.2 (Measurable.forall fun s => measurableSet_setOfPred.1 ?_)
        have hls := (hev (qpar s)).comp hl
        have hgs := (hev (qpar s)).comp hg
        have hex : Measurable fun w : (ℚ≥0 → ℝ) × C(Ipar, ℂ) × C(Ipar, ℂ) × AnnularCut × Y =>
            Complex.exp (Complex.I * w.2.2.1 (qpar s)) :=
          Complex.measurable_exp.comp (hls.const_mul _)
        refine MeasurableSet.inter (measurableSet_eq_fun hex
          (((IGBlueprint.Lib.N20_1T.measurable_tipM _).comp measurable_extW).comp hz)) ?_
        refine MeasurableSet.imp (measurableSet_lt measurable_const (Complex.measurable_im.comp hls)) ?_
        exact (hopen.measurableSet.preimage hgs).inter ((measurableSet_eq_fun (hΦ1m.comp hgs) hex).inter
          (measurableSet_eq_fun (hΦ2m.comp hgs) (Complex.measurable_re.comp hls)))
      · exact ((IGBlueprint.Lib.N1_1.measurable_finish.comp measurable_curveOf).comp hg) hstrip
      · refine hQm.preimage ?_
        exact ((measurable_const.prodMk (measurable_curveOf.comp hg)).prodMk hJ).prodMk hy
    exact hSm.analyticSet_image hz
  have hknown : ∀ t : ℝ≥0, Known μ (observed (fun r => Radial.past r t)) {r | τ r ≤ t} := by
    intro t
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from zero_le) with ht | ht
    · refine ⟨∅, @MeasurableSet.empty _ (observed (fun r => Radial.past r t)), ?_⟩
      filter_upwards [key] with r hr
      refine iff_of_false (fun h => ?_) (notMem_empty r)
      exact absurd (hr.2.1.trans_le h) (by rw [← ht]; exact lt_irrefl _)
    set E' := toMeasurable (μ.map (X t)) (G t) with hE'
    refine ⟨X t ⁻¹' E', ?_, ?_⟩
    · have h : Measurable fun pp : (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ => fun q' : ℚ≥0 => pp.1 (q' : ℝ≥0) :=
        Measurable.of_eval fun q' => (measurable_pi_apply (q' : ℝ≥0)).comp measurable_fst
      exact ⟨_, (measurableSet_toMeasurable (μ.map (X t)) (G t)).preimage h, rfl⟩
    · have h1 : ∀ᵐ z ∂μ.map (X t), (z ∈ E' ↔ z ∈ G t) := by
        filter_upwards [(hnull t).toMeasurable_ae_eq] with z hz
        exact Iff.of_eq hz
      filter_upwards [key, ae_of_ae_map (hXm t).aemeasurable h1] with r hr h2
      exact (hr.2.2 t ht).trans h2.symm
  have hτm : AEMeasurable τ μ := by
    refine NullMeasurable.aemeasurable ?_
    have h : @Measurable (NullMeasurableSpace Radial μ) ℝ≥0 _ _ τ := by
      refine measurable_of_Iic fun t => ?_
      obtain ⟨B, hB', hae⟩ := hknown t
      have hBm : MeasurableSet B := by
        obtain ⟨V, hV, rfl⟩ := hB'
        refine hV.preimage ?_
        have hfull : Measurable fun r : Radial =>
            (r.W, r.V, r.life, decide (Continuous r.W ∧ ∀ i, Continuous (r.V i))) :=
          Measurable.of_comap_le le_rfl
        have hW : Measurable fun r : Radial => r.W := measurable_fst.comp hfull
        have hVm : Measurable fun r : Radial => r.V := (measurable_fst.comp measurable_snd).comp hfull
        have hlm : Measurable fun r : Radial => r.life :=
          (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hfull
        unfold Radial.past
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun u => (measurable_pi_apply (min t u)).comp hW
        · exact Measurable.of_eval fun i => Measurable.of_eval fun u =>
            (measurable_pi_apply (min t u)).comp ((measurable_pi_apply i).comp hVm)
        · exact Measurable.ite (measurableSet_le hlm measurable_const) hlm measurable_const
      have e : ({r | τ r ≤ t} : Set Radial) =ᵐ[μ] B := by
        filter_upwards [hae] with r hr
        exact propext hr
      exact hBm.nullMeasurableSet.congr e.symm
    exact h
  exact ⟨τ, ⟨hτm, hknown⟩, key.mono fun r h => h.1⟩

end IGBlueprint.CutRoute


/-! ### The reference line (words of the reference coupling) -/

namespace IGBlueprint.QLines

open IGBlueprint

end IGBlueprint.QLines

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines Real
open scoped Topology

def RefOrdered (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → (refWord p I).ordered

def RefLineS (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → TipRead I → ∀ x ∈ Ioo 0 I.modulus,
    ∃ G : Radial → Curve, Measurable G ∧ ∀ᵐ r ∂radial p.q 0 (refWord p I), RefLine I x r (G r)

/-- PART 1 from the two statements about the radial reference -/
theorem lineAt_of_ref (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hR : RefLineS p)
    (I : AnnularCut) (hI : I.marked) (hs : I.separated) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus) :
    LineAt p I x := by
  have ht : TipRead I := hI.2.2.2.2.2.2.2.1
  have hr0 : 0 < p.r := hp.2.1.trans hp.2.2
  have hl : 0 < lam p.q := by unfold lam; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hρ : -2 < p.ρ := by
    have := div_pos hr0 hl
    have e : p.ρ = p.r / lam p.q - 2 := by
      unfold PairParameters.ρ PairParameters.left PairParameters.right; ring
    rw [e]; linarith
  have hxw : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (hO I hI hs ht).2 (0 : Fin 1)
    have e : (refWord p I).gap (0 : Fin 1) = refForce I + 2 * π - (refRay I).w I.time := by
      change refForce I + 2 * π * (((1 : ℤ)) : ℝ) - (refRay I).w I.time = _
      push_cast; ring
    rwa [e] at h
  have hfin : IsFiniteMeasure (radial p.q 0 (refWord p I)) := by
    obtain ⟨E, F, X, B, hsde, -, hmap⟩ :=
      IGBlueprint.Lib.N21_2Fin.radialLaw_recip (q := p.q) (μ := 0) hρ hxw
    have := hsde.1
    change IsFiniteMeasure (radial p.q 0 (CircleWord.reciprocal ((refRay I).w I.time) (refForce I) p.ρ))
    rw [← hmap]
    infer_instance
  refine ⟨hfin, ?_⟩
  obtain ⟨G, -, hG⟩ := hR I hI hs ht x hx
  have h1 : ∀ᵐ r ∂radial p.q 0 (refWord p I), r.life = ⊤ ∧ Continuous r.W :=
    (IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hxw).mono fun r h => ⟨h.1, h.2.1⟩
  have h2 : ∀ᵐ r ∂radial p.q 0 (refWord p I), IGBlueprint.Lib.N23_1Fin.AllGen r.W :=
    IGBlueprint.Lib.N79_1RefTail.ae_allGen_reciprocal (μ := 0) (w := (refRay I).w I.time)
      (v := refForce I) hp.1.1 hρ hxw
  filter_upwards [hG, h1, h2] with r hr hlife hgen
  obtain ⟨-, hstart, -, -, hlev, -, ⟨e, -, hg, hst, t, htt, hj⟩, τ, hτ, Pt, hc, hinj, hPu, hcov, hcont, hA⟩ := hr
  have hA' : G r = arcOf Pt τ := hA
  obtain ⟨-, has, haf, -⟩ := arc_facts hc hinj hτ le_rfl
  refine ⟨τ, hτ, ?_, Pt, hc, hinj, ?_, ?_, hPu, hcov, hcont, hlife.2, fun u _ => ?_, ?_⟩
  · rw [hlife.1]; exact ENNReal.coe_lt_top
  · rw [hA', has] at hstart
    exact OnePoint.coe_injective hstart
  · rw [hA', haf] at hlev
    obtain ⟨z, hz, hze⟩ := hlev
    rw [← OnePoint.coe_injective hze]
    exact hz
  · have h := hgen.gen 0 u
    have e0 : IGBlueprint.Lib.RadSew.shiftW r.W 0 = r.W := funext fun v => by
      simp [IGBlueprint.Lib.RadSew.shiftW]
    rwa [e0] at h
  · rw [← hA']
    exact ⟨e, hg, hst, t, htt, hj⟩

end IGBlueprint.CutRoute

/-! ### A cut is a standard Borel space -/

namespace IGBlueprint.CutRoute

open IGBlueprint

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

theorem cutStop_of_ref (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hL : RefLineS p)
    (hM : ∀ I : AnnularCut, I.marked → I.separated → ModulusAlong I)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I)
    (hA : GrowthAnalytic) : CutStop p :=
  haveI := cut_standard
  cutStop_of_parts p (fun I hI hs x hx => lineAt_of_ref p hp hO hL I hI hs x hx) hM hR hA

end IGBlueprint.CutRoute
namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

end IGBlueprint.CutRoute

end

/-! Copied unchanged from IGBlueprint.Lib.N10_9MsFin, which imports an older form of the ordered data. -/
section
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N10_9Fin
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical
open IGBlueprint
open IGBlueprint.Lib.N1_1 (Lc Lc_nonneg measurable_Lc)
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology
local notation "I" => unitInterval


end IGBlueprint.Lib.N10_9Fin
end
end

/-! Copied unchanged from IGBlueprint.Lib.N27_3FinCode, which imports an older form of the ordered data. -/
section
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N27_3Fin
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N22_1Fin (StdAe Good Adm)
open IGBlueprint.Lib.N24_3Fin (F mapOf)
open IGBlueprint.Lib.N4_1Chain (clos)
open IGBlueprint.Lib.N25_6Fin (fold)

end IGBlueprint.Lib.N27_3Fin
end
end

/-! Copied unchanged from IGBlueprint.Lib.N30_1Proof, which imports an older form of the ordered data. -/
section
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N30_1Proof
open IGBlueprint IGBlueprint.Lib.N30_1FinKoebe IGBlueprint.Lib.N30_1Fin


end IGBlueprint.Lib.N30_1Proof
end
end

/-! Copied unchanged from IGBlueprint.Lib.N47_3FinCrv, which imports an older form of the ordered data. -/
section
set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N47_3Fin
open Set Filter Topology
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
local notation "𝕀" => unitInterval
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

end IGBlueprint.Lib.N47_3Fin
end
end

/-! ### ModulusAlong: part N79_BoundaryClass -/
section

/-! The boundary points of the disc at one time, followed backward along the
radial flow. A point of the unit circle, written as an angle within one turn
of the driver, either stays strictly between two lifts of the driver down to
time zero, or is the tip of an earlier time, reached from one of the two
sides. The order of the angles decides which: the angles that reach the tip
from the upper side are an upper interval, those that reach it from the lower
side a lower interval, and in between the base point increases. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_Boundary
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

variable {W : Angle} {τ : ℝ≥0} {θ θ₁ θ₂ : ℝ}


end IGBlueprint.Lib.N79_Boundary
end
end

/-! ### ModulusAlong: part N79_BoundaryRead -/
section

/-! An injective holomorphic map of a ring into the unit disc, without zeros
and of modulus tending to one at the inner circle, extends to the inner circle.
It goes once around the unit circle there, and against the direction of the
inner circle. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N79_Boundary
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_1FinKoebe (Ann)


end IGBlueprint.Lib.N79_Boundary
end
end

/-! ### ModulusAlong: part N79_GrownArms -/
section

/-! The two parts of the new inner edge of a slit cut read the two sides of the slit.

`M` is the ring map of the old cut in the disc uniformization at time `s₀` of the driving ray `e`, `g` the ring map of
the disc minus the hull grown to the time `t'`, `α` the line in the strip and `σ` the capacity time along the line.
The statement is that the new inner edge `y ↦ Φ (y i)` reads, from the tip `d`, first the side of the slit and the old
edge up to the force mark, and then the other side. -/

open Complex Set Metric Filter
open scoped Real Topology NNReal

namespace IGBlueprint.Lib.N79_Arms
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
open IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N79_Boundary
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

end IGBlueprint.Lib.N79_Arms
end

/-! ### ModulusAlong: part RingGrowthFill -/
section

/-!
# Ring growth: the filled hulls of a curve in the disc

For `A` compact in the unit disc, the outer part of the disc is the component which holds a collar of the circle. From this
come the facts of `GoalFill`: the filled hulls are compact and connected with a ring as complement, grow with the curve, and
nothing is lost on either side of a time except closed pockets.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

end IGBlueprint.Lib.RingGrowth
end

/-! ### ModulusAlong: part RingGrowthCont -/
section

/-!
# Ring growth: the modulus is continuous

A limit of the ring maps (from the left) or of their inverses (from the right) is again an essential map of rings, and
`GoalGrow` gives the missing inequality. `power_le` keeps the outer circle under control along the family.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth


end IGBlueprint.Lib.RingGrowth
end

/-! ### ModulusAlong: part RingGrowthLength -/
section

/-!
# Ring growth: a hull which comes near the circle has a small modulus

Each circle about the nearest boundary point, of radius between the distance `δ` and `1`, meets the hull, so it has an arc in
`ball 0 1 \ K` from the hull to the unit circle. Along it `log ‖f⁻¹‖` climbs from `-m` to `0`. Cauchy–Schwarz on the arc and
the area formula give `m * log (1 / δ) ≤ 2 π²`.
-/

set_option autoImplicit false

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

end IGBlueprint.Lib.RingGrowth
end

/-! ### ModulusAlong: part RingGrowthMap -/
section

/-!
# Ring growth: the ring map exists

Invert at a point `p` of the complement, apply Koebe's theorem for two holes, and map the two discs to the
complement of a ring by an explicit Möbius transformation. Which circle corresponds to the hull is decided by
connectedness; `w ↦ ρ / w` swaps them if necessary.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped ComplexConjugate
open IGBlueprint.Lib.N30_1FinKoebe (Ann Config Round dom)

namespace IGBlueprint.Lib.RingGrowth


end IGBlueprint.Lib.RingGrowth
end

/-! ### ModulusAlong: part RingGrowthAll -/
section

/-!
# Ring growth

The complement of a growing hull in a simply connected domain is the conformal image of a ring whose modulus is
continuous, strictly decreasing, and tends to `0` when the tip comes to the boundary.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.RingGrowth

end IGBlueprint.Lib.RingGrowth
end

/-! ### ModulusAlong: part GrownRing -/
section

/-! The ring map of a hull, up to the closed ring.

The hull is the fill in the disc of `closedBall 0 q` together with a path. A ring map of `disc \ K` extends continuously
to the closed ring, takes the unit circle onto itself one to one, and can be turned so that `1` is fixed. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownRing
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)


end IGBlueprint.Lib.GrownRing
end

/-! ### ModulusAlong: part GrownLift -/
section

/-! The ring map of a hull, read on the closed strip.

`g` maps the closed ring `e^{-s} ≤ |z| ≤ 1` into the disc, the open ring onto the disc minus a hull `K` that
contains `closedBall 0 (e^{-m})`, the unit circle onto itself, and `g 1 = 1`. Then `g (exp (w - s)) = exp (Φ w - m)`
for a continuous `Φ` on the strip `0 ≤ re w ≤ s`, which keeps the strip structure: it commutes with the translation by
`2πi`, sends `s` to `m` and the outer edge at heights `(0, 2π)` into the same heights. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownLift


end IGBlueprint.Lib.GrownLift
end

/-! ### ModulusAlong: part GrownDriver -/
section

/-! The corner of the inner edge at which a slit map reads a given point.

`m` is a conformal map of the ring `a < |z| < 1` into a domain `U` which is uniformized by `v` from the disc. The inner
circle goes into a set `Z` outside `U` (the stub with its slit), the outer circle and the rest of `U` into a closed set
`F` away from `Z`. Then every point `v (cis θ)` of `Z` is the value of `m` at an inner point `z₀` at which `v⁻¹ ∘ m`
tends to `cis θ`. -/

open Complex Set Metric Filter
open scoped Real Topology

namespace IGBlueprint.Lib.GrownDriver
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

end IGBlueprint.Lib.GrownDriver
end

/-! ### ModulusAlong: part GrownTip -/
section

/-!
The corner of a grown cut at which the driving ray's own driver reads the tip is the point of the new inner circle that the
ring map sends to the end of the grown line.  `exists_tip` is stated on the ring map `M` of the old cut alone.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Function
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.GrownTip
open IGBlueprint
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.GrownRing (cAnn subset_closure_ann)
open IGBlueprint.Lib.RingGrowth (fill outer)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable


end IGBlueprint.Lib.GrownTip
end
end

/-! ### ModulusAlong: part GrownRigid -/
section

/-!
A conformal bijection of the ring `r < |z| < 1` onto itself that keeps the outer edge is a rotation.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.GrownRigid
open IGBlueprint.Lib.N30_1FinKoebe (Ann)


end IGBlueprint.Lib.GrownRigid
end
end

/-! ### ModulusAlong: part Grow -/
section











/-!
The grown cut exists: the root.  Data: `board2/x2/Joint6.lean` ca3b50b9a799 (the sections above are its data sections, through `S79GaussianData`).
`grown_exists` is proved from the lemmas `piece_*` below.

The growth is done in the ring coordinates of the old cut: `K t` is the closed disc of radius `exp (-modulus)` together with
`exp (A [0,t] - modulus)`, holes filled.  The modulus of `disc \ K t` is continuous (`goalLeft`, `goalRight`), starts at the
old modulus and is small when the line comes near the unit circle (`goalLength`), so it takes every value in between.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))

/-- radius of the inner circle -/
def q (I : AnnularCut) : ℝ := Real.exp (-I.modulus)

/-- the line in the ring of `I` -/
def lineProj (I : AnnularCut) (A : Curve) (t : ℝ) : ℂ := Complex.exp (value (A.run t) - (I.modulus : ℂ))

/-- the grown hull in the unit disc -/
def hullAt (I : AnnularCut) (A : Curve) (t : ℝ) : Set ℂ :=
  Lib.RingGrowth.fill (ball 0 1) (closedBall 0 (q I) ∪ lineProj I A '' Icc 0 t)

def cAnn (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
def cStrip (s : ℝ) : Set ℂ := {w | w.re ∈ Icc 0 s}

/-- the ring map of `disc \ K`, up to the closed ring, fixed by `g 1 = 1` -/
structure ClosedRing (K : Set ℂ) (s : ℝ) (g : ℂ → ℂ) : Prop where
  cont : ContinuousOn g (cAnn (Real.exp (-s)))
  diff : DifferentiableOn ℂ g (Ann (Real.exp (-s)) 1)
  bij : BijOn g (Ann (Real.exp (-s)) 1) (ball 0 1 \ K)
  edge : BijOn g (sphere 0 1) (sphere 0 1)
  one : g 1 = 1

/-- the reading of the new closed strip in the old one -/
structure Lifted (I : AnnularCut) (g : ℂ → ℂ) (s : ℝ) (Φ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Φ (cStrip s)
  eq : ∀ w ∈ cStrip s, Complex.exp (Φ w - I.modulus) = g (Complex.exp (w - s))
  strip : ∀ w : ℂ, w.re ∈ Ioo 0 s → Φ w ∈ I.openStrip
  out : Φ s = I.modulus
  edge : ∀ y ∈ Ioo 0 fullTurn, ∃ y' ∈ Ioo 0 fullTurn, Φ (s + y * Complex.I) = I.modulus + y' * Complex.I
  turn : ∀ w ∈ cStrip s, Φ (w + fullTurn * Complex.I) = Φ w + fullTurn * Complex.I

/-- the two arm conditions of `grownAlong`, for the driver `d` and the force mark `F` -/
def Arms (I : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (d F : ℝ) : Prop :=
  (∀ y ∈ Icc d F, ∃ z, pt z ∈ (I.pieces B true).1.trace ∧ Φ (y * Complex.I) = z) ∧
    ∀ y ∈ Icc F (d + fullTurn), ∃ z, pt z ∈ (I.pieces B true).2.trace ∧ Φ (y * Complex.I) = z

lemma continuous_run (c : Curve) : Continuous c.run := by
  have h : c.run = fun t => c.rep (projIcc (0:ℝ) 1 zero_le_one t) := by
    funext t
    unfold Curve.run
    by_cases ht : t ∈ unitInterval
    · rw [dif_pos ht, projIcc_of_mem zero_le_one ht]
    · rw [dif_neg ht]
      by_cases h0 : t < 0
      · rw [if_pos h0, projIcc_of_le_left zero_le_one h0.le]; rfl
      · have h1 : 1 ≤ t := by
          by_contra h1
          exact ht ⟨not_lt.1 h0, (not_le.1 h1).le⟩
        rw [if_neg h0, projIcc_of_right_le zero_le_one h1]; rfl
  rw [h]
  exact c.rep.continuous.comp continuous_projIcc

/-! ### The open pieces -/

lemma hull_at (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) : Hull (hullAt I A T) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  exact (hHull T ⟨hT.1.le, hT.2⟩).1

/-- PIECE ring. The ring map of the disc minus the grown hull extends to the closed ring, outer circle one to one, and a
rotation makes it send `1` to `1`. (`goalBoundary_full` on the two complementary discs; local connectivity of the hull.) -/
theorem piece_ring (I : AnnularCut) (A : Curve) (T s : ℝ) (f : ℂ → ℂ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hf : RingMap (hullAt I A T) s f) : ∃ g, ClosedRing (hullAt I A T) s g := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2.le
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := Lib.GrownRing.exists_closed (q I) T s (lineProj I A) f hq0 hq1 hT.1.le
    (hcont.mono hsub) (fun t ht => hball t (hsub ht)) h0 (hHull T ⟨hT.1.le, hT.2⟩).1 hf
  exact ⟨g, ⟨h1, h2, h3, h4, h5⟩⟩

/-- PIECE lift. The closed ring map lifts to the strips. -/
theorem piece_lift (I : AnnularCut) (K : Set ℂ) (s : ℝ) (g : ℂ → ℂ) (hm : 0 < I.modulus) (hs : 0 < s)
    (hK : closedBall 0 (q I) ⊆ K) (hg : ClosedRing K s g) : ∃ Φ, Lifted I g s Φ := by
  obtain ⟨Φ, h1, h2, h3, h4, h5, h6⟩ := Lib.GrownLift.exists_lift I.modulus s K g hs hK hg.cont hg.diff hg.bij
    hg.edge hg.one
  exact ⟨Φ, ⟨h1, h2, h3, h4, h5, h6⟩⟩

section S2Facts

/-! Lifted as they stand from s2's green root (GrowthEdgeRootCheck.lean 855762f88931). A module cannot hold them
before the data of block Q is in the tree. -/

open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he.1, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((IGBlueprint.Lib.N27_3Fin.isCompact_trace I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem finish_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).finish = g c.finish := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N4_3Rep.finish_ofRaw,
    IGBlueprint.Lib.N17_2Chart.comp_apply]
  exact congrArg g (IGBlueprint.Lib.N17_2Chart.run_coe c 1).symm

theorem contOn_atInf {f : ℂ → ℂ} (hf : Continuous f) {S : Set Sph} (hS : ∀ p ∈ S, ∃ z, p = pt z) :
    ContinuousOn (atInfinity f) S := by
  intro p hp
  obtain ⟨z, rfl⟩ := hS p hp
  have : ContinuousAt (atInfinity f) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hf).continuousAt)
  exact this.continuousWithinAt

/-- The segment of the inner edge of a marked cut, as a curve. -/
theorem edge_line (a b : ℝ) :
    (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace
        ⊆ pt '' ((fun s : ℝ => (s : ℂ) * Complex.I) '' uIcc a b)) ∧
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  refine ⟨?_, ?_⟩
  · rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, ⟨a + t * (b - a), ?_, rfl⟩, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [finish_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_finish]
    rfl

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = (I.stub.join (B.map (I.logPoint ∘ value))) ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

end S2Facts

/-- PIECE edge (s2's `strip_facts.edge`): the inner circle of the ring goes into the stub. -/
theorem piece_edge (I : AnnularCut) (hI : I.marked) : ∀ z : ℂ, ‖z‖ = q I → I.map (pt z) ∈ I.stub.trace := by
  intro z hz
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero, q] at hz
    exact (Real.exp_pos _).ne hz
  have h := (strip_facts I hI).edge (Complex.log z + (I.modulus : ℂ)) (by
    rw [Complex.add_re, Complex.log_re, hz, q, Real.log_exp, Complex.ofReal_re, neg_add_cancel])
  have e : I.logPoint (Complex.log z + (I.modulus : ℂ)) = I.map (pt z) := by
    show I.map (pt (Complex.exp (Complex.log z + (I.modulus : ℂ) - (I.modulus : ℂ)))) = _
    rw [add_sub_cancel_right, Complex.exp_log hz0]
  rwa [e] at h

/-- PIECE joined (s2's `joined_moves`). -/
theorem piece_joined (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u :=
  joined_moves I B hfc hjoin

/-- PIECE trace of an image (s2's `trace_map'`). -/
theorem piece_trace_map (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) :
    (c.map g).trace = g '' c.trace :=
  trace_map' c g hg

lemma closure_pt_ann {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : closure (pt '' Ann r 1) = pt '' cAnn r := by
  have hc : IsCompact (cAnn r) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun z hz => mem_closedBall_zero_iff.2 hz.2
  have h1 : cAnn r ⊆ closure (Ann r 1) := Lib.GrownRing.subset_closure_ann hr0 hr1
  refine Subset.antisymm (closure_minimal (image_mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    (hc.image OnePoint.continuous_coe).isClosed) ?_
  exact (image_mono h1).trans (image_closure_subset_closure_image OnePoint.continuous_coe)

lemma pole_notin_region (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 : pole ∈ I.outer.paths.1.trace :=
    hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
  exact connectedComponentIn_subset _ _ h (Or.inl h1)

/-- The map of the old cut on the closed ring. -/
lemma map_facts (I : AnnularCut) (hI : I.marked) :
    ContinuousOn (fun z => I.map (pt z)) (cAnn (q I)) ∧
    MapsTo (fun z => I.map (pt z)) (Ann (q I) 1) I.region ∧
    InjOn (fun z => I.map (pt z)) (Ann (q I) 1) ∧
    DifferentiableOn ℂ (fun z => value (I.map (pt z))) (Ann (q I) 1) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hIcl : closure (pt '' AnnularCut.ring I.modulus) = pt '' cAnn (q I) := closure_pt_ann hq0 hq1
  have hreg : ∀ z ∈ Ann (q I) 1, I.map (pt z) ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ Ann (q I) 1, I.map (pt z) ≠ pole := fun z hz h =>
    pole_notin_region I hI (h ▸ (hreg z hz).1)
  refine ⟨?_, hreg, fun x hx y hy h =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h), fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt⟩
  have h1 := hext.2
  rw [hIcl] at h1
  exact h1.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)

/-- The inverse of the disc chart of the old observation. -/
lemma chart_inv (I : AnnularCut) (hI : I.marked) : ∀ p ∈ I.outer.region,
    ContinuousAt (fun p => value (InverseOn I.outer.diskChart disc p)) p ∧
      ‖value (InverseOn I.outer.diskChart disc p)‖ < 1 := by
    have hnp := pole_notin_region I hI
    set E : SphereMap := InverseOn I.outer.diskChart disc with hE
    have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
    set C : ℂ → ℂ := fun z => value (I.outer.diskChart (pt z)) with hC
    have hCb := hdisk.1.2.2.1
    have hCm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ∈ I.outer.region := fun z hz =>
      hCb.mapsTo ⟨z, hz, rfl⟩
    have hCfin : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz e =>
      hnp (e ▸ hCm z hz)
    have hCd : DifferentiableOn ℂ C (ball 0 1) := fun z hz =>
      (hdisk.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hCfin z hz)).differentiableWithinAt
    have hCi : InjOn C (ball 0 1) := fun x hx y hy e => by
      refine OnePoint.coe_injective (hCb.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_)
      show I.outer.diskChart (pt x) = I.outer.diskChart (pt y)
      rw [← Lib.GrownTip.pt_value (hCfin x hx), ← Lib.GrownTip.pt_value (hCfin y hy)]
      exact congrArg pt e
    have hEE : ∀ z ∈ ball (0 : ℂ) 1, E (I.outer.diskChart (pt z)) = pt z := by
      intro z hz
      have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ I.outer.diskChart x = I.outer.diskChart (pt z))
        ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
      exact hCb.injOn h1.1 ⟨z, hz, rfl⟩ h1.2
    have hCo : IsOpen (C '' ball 0 1) := by
      rcases (hCd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected with ⟨c, hc⟩ | ho'
      · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have h2 : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_real]; norm_num
        have h3 := hCi h1 h2 ((hc _ h1).trans (hc _ h2).symm)
        have h4 := congrArg Complex.re h3
        norm_num at h4
      · exact ho' _ Subset.rfl isOpen_ball
    have hk := Lib.RingGrowth.differentiableOn_inv isOpen_ball hCd hCi.bijOn_image
    intro p hp
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hCb.surjOn hp
    have hpfin : p ≠ pole := fun h => hnp (h ▸ hp)
    have hpC : value p = C z := by rw [← e]
    have hEp : E p = pt z := by rw [← e]; exact hEE z hz
    refine ⟨?_, by rw [hEp]; exact mem_ball_zero_iff.1 hz⟩
    have h1 : ContinuousAt (fun p => Function.invFunOn C (ball 0 1) (value p)) p := by
      have h2 : ContinuousAt (Function.invFunOn C (ball 0 1)) (value p) := by
        rw [hpC]
        exact (hk.differentiableAt (hCo.mem_nhds (mem_image_of_mem C hz))).continuousAt
      exact h2.comp (Lib.GrownTip.continuousAt_value hpfin)
    refine h1.congr ?_
    have hVo : IsOpen I.outer.region := hdisk.1.2.1.1
    filter_upwards [hVo.mem_nhds hp] with p' hp'
    obtain ⟨_, ⟨z', hz', rfl⟩, e'⟩ := hCb.surjOn hp'
    have hpC' : value p' = C z' := by rw [← e']
    have hEp' : E p' = pt z' := by rw [← e']; exact hEE z' hz'
    rw [hpC', hEp', hCi.leftInvOn_invFunOn hz']
    rfl
/-- The normalisation of the old cut, read along points of its ring that tend to the outer circle. -/
lemma read_outer (I : AnnularCut) (hI : I.marked) {ι : Type} (l : Filter ι) (v : ι → ℂ) (θ a : ℝ)
    (hv : ∀ᶠ i in l, v i ∈ Ann (q I) 1) (hvt : Tendsto v l (𝓝 (cis θ)))
    (hlim : Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + (θ : ℂ) * Complex.I)) (𝓝 (cis a))) :
    Tendsto (fun i => value (InverseOn I.outer.diskChart disc (I.map (pt (v i))))) l (𝓝 (cis a)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  set m := I.modulus with hmdef
  have hqdef : q I = Real.exp (-m) := rfl
  have hq0 : 0 < q I := Real.exp_pos _
  set F : ℂ → Sph := fun z => I.map (pt z) with hF
  have hFfin : ∀ z ∈ Ann (q I) 1, F z ≠ pole := fun z hz h =>
    pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hz).1)
  set E : SphereMap := InverseOn I.outer.diskChart disc with hE
  -- the point `w'` of the old strip that reads `g z`
  have hlog : ∀ (θ : ℝ) (v : ℂ), v ∈ Ann (q I) 1 →
      let w' : ℂ := (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ))
      w'.re ∈ Ioo 0 m ∧ I.logPoint w' = F v := by
    intro θ v hv w'
    have hv0 : v ≠ 0 := fun h => by
      have := hv.1; rw [h, norm_zero] at this; linarith
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hn : ‖v * cis (-θ)‖ = ‖v‖ := by rw [norm_mul, Lib.ArcNonconstancy.norm_cis, mul_one]
    have hc0 : v * cis (-θ) ≠ 0 := mul_ne_zero hv0 (Complex.exp_ne_zero _)
    have hre : w'.re = m + Real.log ‖v‖ := by
      show ((m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ))).re = _
      rw [Complex.add_re, Complex.add_re, Complex.log_re, hn]
      simp
    have hlq : Real.log (q I) = -m := by rw [hqdef, Real.log_exp]
    have h2 := Real.log_lt_log hq0 hv.1
    have h3 := Real.log_neg hvp hv.2
    refine ⟨⟨by rw [hre]; linarith, by rw [hre]; linarith⟩, ?_⟩
    have h4 : Complex.exp (w' - (m : ℂ)) = v := by
      have h5 : w' - (m : ℂ) = (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ)) := by
        show (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v * cis (-θ)) - m = _
        ring
      rw [h5, Complex.exp_add, Complex.exp_log hc0]
      show cis θ * (v * cis (-θ)) = v
      have h6 : cis θ * cis (-θ) = 1 := by
        rw [cis, cis, ← Complex.exp_add]
        simp
      linear_combination v * h6
    show I.map (pt (Complex.exp (w' - (m : ℂ)))) = F v
    rw [h4]
  have hval : ∀ p : Sph, p ≠ pole → localCoord E (value p) = value (E p) := fun p hp => by
    show value (E (pt (value p))) = value (E p)
    rw [Lib.GrownTip.pt_value hp]
  set w' : ι → ℂ := fun i => (m : ℂ) + (θ : ℂ) * Complex.I + Complex.log (v i * cis (-θ)) with hw'
  have h1 : Tendsto (fun i => v i * cis (-θ)) l (𝓝 1) := by
    have h2 := hvt.mul_const (cis (-θ))
    have h3 : cis θ * cis (-θ) = 1 := by rw [cis, cis, ← Complex.exp_add]; simp
    rwa [h3] at h2
  have h2 : Tendsto w' l (𝓝 ((m : ℂ) + (θ : ℂ) * Complex.I)) := by
    have h3 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.log_one] at h3
    simpa [hw', Function.comp_def] using h3.const_add ((m : ℂ) + (θ : ℂ) * Complex.I)
  have h3 : Tendsto w' l (𝓝[I.openStrip] ((m : ℂ) + (θ : ℂ) * Complex.I)) :=
    tendsto_nhdsWithin_iff.2 ⟨h2, hv.mono fun i hi => (hlog θ _ hi).1⟩
  refine (hlim.comp h3).congr' (hv.mono fun i hi => ?_)
  show localCoord E (value (I.logPoint (w' i))) = value (E (F (v i)))
  rw [(hlog θ _ hi).2, hval _ (hFfin _ hi)]

/-- The outer circle of the ring goes out of the old region. -/
lemma outer_out (I : AnnularCut) (hI : I.marked) : ∀ y : ℂ, ‖y‖ = 1 → I.map (pt y) ∉ I.outer.region := by
  intro y hy hin
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hfit := hI.2.2.2.2.2.2.2.2
  set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg y) with hθ
  have hθm : θ ∈ Ico 0 (2 * π) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg y)
    rwa [zero_add] at this
  have hcisθ : cis θ = y := by
    have h1 := Complex.norm_mul_exp_arg_mul_I y
    rw [hy, Complex.ofReal_one, one_mul] at h1
    have h2 : Complex.arg y = θ + toIcoDiv Real.two_pi_pos 0 (Complex.arg y) * (2 * π) := by
      rw [hθ, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have h3 : cis θ = Complex.exp (Complex.arg y * Complex.I) := by
      rw [cis, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg y), ?_⟩
      have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
      push_cast at h4 ⊢
      linear_combination (-Complex.I) * h4
    rw [h3, h1]
  obtain ⟨a, hlim⟩ : ∃ a : ℝ,
      Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + (θ : ℂ) * Complex.I)) (𝓝 (cis a)) := by
    rcases hθm.1.eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      have h1 : cis 0 = 1 := by simp [cis]
      rw [h1, ← h0, Complex.ofReal_zero, zero_mul, add_zero]
      exact hfit.1
    · obtain ⟨a, -, ha⟩ := hfit.2.2 θ ⟨h0, hθm.2⟩
      exact ⟨a, ha⟩
  set v : ℕ → ℂ := fun n => ((Real.exp (-(I.modulus / ((n : ℝ) + 2))) : ℝ) : ℂ) * y with hvdef
  have hvn : ∀ n, ‖v n‖ = Real.exp (-(I.modulus / ((n : ℝ) + 2))) := fun n => by
    simp only [hvdef, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hy, mul_one]
  have hmn : ∀ n : ℕ, 0 < I.modulus / ((n : ℝ) + 2) ∧ I.modulus / ((n : ℝ) + 2) < I.modulus := fun n =>
    ⟨div_pos hm (by positivity), div_lt_self hm (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)⟩
  have hvA : ∀ n, v n ∈ Ann (q I) 1 := fun n => by
    refine ⟨?_, ?_⟩
    · rw [hvn, q]; exact Real.exp_lt_exp.2 (by linarith [(hmn n).2])
    · rw [hvn, Real.exp_lt_one_iff]; linarith [(hmn n).1]
  have hvt : Tendsto v atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => I.modulus / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 := (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp h0.neg
    have h2 : (Complex.ofReal ∘ Real.exp) (-0) = 1 := by simp
    rw [h2] at h1
    have h3 := h1.mul_const y
    rwa [one_mul] at h3
  have h1 := read_outer I hI atTop v θ a (Eventually.of_forall hvA) (by rw [hcisθ]; exact hvt) hlim
  have h2 : Tendsto (fun n => I.map (pt (v n))) atTop (𝓝 (I.map (pt y))) := by
    have h3 := (map_facts I hI).1 y ⟨by rw [hy]; exact hq1.le, hy.le⟩
    refine h3.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hvt, Eventually.of_forall fun n => ?_⟩)
    exact ⟨(hvA n).1.le, (hvA n).2.le⟩
  have h4 := tendsto_nhds_unique ((chart_inv I hI _ hin).1.tendsto.comp h2) h1
  have h5 := (chart_inv I hI _ hin).2
  rw [h4, Lib.ArcNonconstancy.norm_cis] at h5
  exact lt_irrefl _ h5

/-- The line in the strip of `I`: its points are finite, it is continuous and simple, and `logPoint` carries it
continuously. -/
lemma line_carried (I : AnnularCut) (A : Curve) (hI : I.marked) (hA : LineData I A) :
    (∀ u ∈ Icc (0 : ℝ) 1, A.run u = pt (value (A.run u))) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, (value (A.run u)).re ∈ Ico 0 I.modulus) ∧
    ContinuousOn (fun u => value (A.run u)) (Icc 0 1) ∧ InjOn (fun u => value (A.run u)) (Icc 0 1) ∧
    ContinuousOn (I.logPoint ∘ value) A.trace := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, A.run u = pt (α u) := fun u hu => by
    obtain ⟨w, hw, -⟩ := hrun u hu
    simp only [hα, hw]; rfl
  have hαre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 I.modulus := fun u hu => by
    obtain ⟨w, hw, h⟩ := hrun u hu
    have : α u = w := by simp only [hα, hw]; rfl
    rw [this]; exact h
  have hαc : ContinuousOn α (Icc 0 1) := by
    intro t ht
    have h1 : ContinuousAt value (A.run t) := by
      rw [hpt t ht]
      exact Lib.GrownTip.continuousAt_value (OnePoint.coe_ne_infty _)
    exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
  have hαi : InjOn α (Icc 0 1) := fun a ha b hb e => by
    refine hA.1 ha hb ?_
    rw [hpt a ha, hpt b hb, e]
  have hFc := (map_facts I hI).1
  -- the line is carried continuously
  have hfc : ContinuousOn (I.logPoint ∘ value) A.trace := by
    have h1 : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus} := by
      refine hFc.comp (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn ?_
      intro w hw
      have h : ‖Complex.exp (w - (I.modulus : ℂ))‖ = Real.exp (w.re - I.modulus) := by
        rw [Complex.norm_exp]; simp
      refine ⟨?_, ?_⟩
      · show q I ≤ ‖Complex.exp (w - (I.modulus : ℂ))‖
        rw [h, q]; exact Real.exp_le_exp.2 (by linarith [hw.1])
      · show ‖Complex.exp (w - (I.modulus : ℂ))‖ ≤ 1
        rw [h, Real.exp_le_one_iff]; linarith [hw.2]
    refine h1.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨u, hu, rfl⟩ := hp
      refine (Lib.GrownTip.continuousAt_value ?_).continuousWithinAt
      rw [hpt u hu]; exact OnePoint.coe_ne_infty _
    · obtain ⟨u, hu, rfl⟩ := hp
      exact Ico_subset_Icc_self (hαre u hu)
  exact ⟨hpt, hαre, hαc, hαi, hfc⟩

/-- A cut of a ray's prefix at a parameter is a shorter prefix, later parameters giving later times. -/
lemma ray_cut {e : PlaneRay} (hg : e.generated) (t : ℝ) (hC : (e.prefixTo t).start ≠ (e.prefixTo t).finish)
    {x1 x2 : ℝ} (h1 : x1 ∈ Ioc 0 1) (h2 : x2 ∈ Ioc 0 1) (h12 : x1 < x2) :
    ∃ s1 s2 : ℝ, s1 < s2 ∧ s2 ≤ t ∧ (e.prefixTo t).part 0 x1 = e.prefixTo s1 ∧
      (e.prefixTo t).part 0 x2 = e.prefixTo s2 := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => Lib.N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hF0 : F 0 = pt 0 := hFnonpos 0 le_rfl
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx => if_neg (not_le.2 hx)
  have h10 : p 1 ≠ p 0 := by
    rw [hp, hp]
    show F 1 ≠ F 0
    rw [hF0, hFpos 1 one_pos, Real.log_one, add_zero, ← Lib.N27_1.PrefixState.finish_prefixTo hg t,
      ← Lib.N27_1.PrefixState.start_prefixTo hg t]
    exact hC.symm
  have hL : 0 < Curve.clock p 1 := Lib.N5_2.clock_pos_of_ne p h10
  have key : ∀ x ∈ Ioc (0 : ℝ) 1, ∃ U : unitInterval, 0 < (U : ℝ) ∧ (Lib.N4_3Rep.Phi p U : ℝ) = x ∧
      (e.prefixTo t).part 0 x = e.prefixTo (t + Real.log U) := by
    intro x hx
    obtain ⟨U, hU⟩ := Lib.N4_3Rep.Phi_surj p hL ⟨x, hx.1.le, hx.2⟩
    have hUx : (Lib.N4_3Rep.Phi p U : ℝ) = x := congrArg Subtype.val hU
    have hU0 : 0 < (U : ℝ) := by
      rcases U.2.1.lt_or_eq with h | h
      · exact h
      · have h0 : U = 0 := Subtype.ext h.symm
        rw [h0, Lib.N4_3Rep.Phi_zero p hL] at hUx
        exact absurd hUx (ne_of_lt hx.1)
    refine ⟨U, hU0, hUx, ?_⟩
    rw [hc, ← hUx, Lib.N1_1J.part0_Phi hF hL U (hUx ▸ hx.1)]
    show Curve.ofFun (fun y => F (U * y)) =
      Curve.ofFun fun y => if y ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log y))
    congr 1
    funext y
    by_cases hy : y ≤ 0
    · rw [if_pos hy]
      exact hFnonpos _ (mul_nonpos_of_nonneg_of_nonpos hU0.le hy)
    · have hy' : 0 < y := lt_of_not_ge hy
      rw [if_neg hy, hFpos ((U : ℝ) * y) (mul_pos hU0 hy'), Real.log_mul hU0.ne' hy'.ne', add_assoc]
  obtain ⟨U1, h10', h1x, e1⟩ := key x1 h1
  obtain ⟨U2, h20', h2x, e2⟩ := key x2 h2
  have hU : (U1 : ℝ) < U2 := by
    by_contra h
    have h3 : (Lib.N4_3Rep.Phi p U2 : ℝ) ≤ Lib.N4_3Rep.Phi p U1 :=
      Lib.N4_3Rep.Phi_mono p (show U2 ≤ U1 from not_lt.1 h)
    rw [h1x, h2x] at h3
    exact absurd h12 (not_lt.2 h3)
  refine ⟨_, _, by linarith [Real.log_lt_log h10' hU], ?_, e1, e2⟩
  linarith [Real.log_nonpos h20'.le U2.2.2]

/-- The capacity time of a prefix of a ray is read from the curve. -/
lemma ray_time {e : PlaneRay} (hg : e.generated) {s1 s2 : ℝ} (h : e.prefixTo s1 = e.prefixTo s2) : s1 = s2 := by
  have htr : e.trace s1 = e.trace s2 := by
    rw [← Lib.N26_1.prefixTo_finiteTrace_eq (hg s1), ← Lib.N26_1.prefixTo_finiteTrace_eq (hg s2), h]
  exact Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _)
    ((hg s1).2.2.2 s1 le_rfl).2.1.1 (htr ▸ ((hg s2).2.2.2 s2 le_rfl).2.1.1)

/-- PIECE stub. The stub lengthened by the line up to time `T` is a longer prefix of the driving ray, and the whole line
is a still longer prefix of the same ray. -/
theorem piece_stub (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) : ∃ t' > I.time,
      (∃ e : PlaneRay, e.generated ∧ stubAfter I (A.part 0 T) = e.prefixTo t' ∧
        ∃ t'' > t', stubAfter I A = e.prefixTo t'') ∧
      I.stub.StrictPrefix (stubAfter I (A.part 0 T)) ∧
      (stubAfter I (A.part 0 T)).finish = I.logPoint (value (A.part 0 T).finish) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨e, hg, hst, t'', ht'', h''⟩ := hD
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  set B : ℝ → Curve := fun u => A.part 0 u with hB
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((B u).map G).start := by
    intro u hu
    have hst' : (B u).start = pt (I.driver * Complex.I) := by
      show (A.part 0 u).start = _
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  set M : ℝ → Sph := fun u => I.map (pt (Complex.exp (α u - I.modulus))) with hM
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (I.stub.join ((B u).map G)).finish = M u := by
    intro u hu
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M u
    rw [Lib.N31_6.finish_part]
    rfl
  -- where the points of the line go
  have hring : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (α u).re → Complex.exp (α u - I.modulus) ∈ Ann (q I) 1 := by
    intro u hu h
    have hn : ‖Complex.exp (α u - I.modulus)‖ = Real.exp ((α u).re - I.modulus) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [hn, q]; exact Real.exp_lt_exp.2 (by linarith)
    · rw [hn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M u ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · exact hnp (h ▸ ((map_facts I hI).2.1 (hring u hu h0)).1)
    · have hn : ‖Complex.exp (α u - I.modulus)‖ = q I := by
        rw [Complex.norm_exp, q]; congr 1; rw [Complex.sub_re, Complex.ofReal_re, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 → u2 ≤ 1 → ∀ c : Sph, c ≠ pole → ∃ u ∈ Icc u1 u2, M u ≠ c := by
    intro u1 u2 h1 h12 h2 c hc
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1 h2
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc
      (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) h12 (hαc.mono hsub)
      (hαi.mono hsub) (fun u hu => hαre u (hsub hu)) hc h
  -- the whole line, and the order of the cuts
  have hX1 : I.stub.join ((B 1).map G) = e.prefixTo t'' := by
    have : B 1 = A := Lib.StrongMarkov.part_zero_one' A
    rw [this]; exact h''
  set C : Curve := e.prefixTo t'' with hCdef
  have hCne : C.start ≠ C.finish := by
    have h1 : C.start = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
    have h2 : C.finish = M 1 := by rw [← hX1]; exact hfin 1 (right_mem_Icc.2 zero_le_one)
    have h3 : (0 : ℝ) < (α 1).re := by
      have hfs : A.finish ∈ I.strip := hA.2.2.1
      obtain ⟨w, hw, ew⟩ := hfs
      have : α 1 = w := by
        show value A.finish = w
        rw [← ew]; rfl
      rw [this]; exact hw.1
    have h4 : M 1 ∈ I.region := (map_facts I hI).2.1 (hring 1 (right_mem_Icc.2 zero_le_one) h3)
    have h5 : pt 0 ∈ I.stub.trace := by
      rw [hst]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg _⟩
    rw [h1, h2]
    intro h
    exact h4.2 (h ▸ hstubfill h5)
  have hLcC : 0 < Lib.N1_1.Lc C := Lib.N1_1.Lc_pos_of_ne hCne
  have hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      (I.stub.join ((B u).map G)).Prefix (I.stub.join ((B v).map G)) := by
    intro u v h0 huv h1
    rcases huv.eq_or_lt with rfl | huv'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨h0.le, huv.trans h1⟩
    set R : Curve := A.part u v with hR
    have hRA : R.trace ⊆ A.trace := by
      rw [hR, Lib.N15_1.trace_part A h0.le huv h1]; exact image_mono (Icc_subset_Icc h0.le h1)
    have hBR : (B u).finish = R.start := by
      rw [hR]; show (A.part 0 u).finish = _; rw [Lib.N31_6.finish_part, Lib.N31_6.start_part]
    have hsplit : B v = (B u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' h1).symm
    have hGBR : ((B u).map G).finish = (R.map G).start := by
      rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc, Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
    have hsj : I.stub.join ((B v).map G) = (I.stub.join ((B u).map G)).join (R.map G) := by
      rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu) hRA hfc hBR,
        ← Lib.N8_2Arc.join_assoc (hjoin u hu) hGBR]
    rw [hsj]
    exact Lib.N10_9Fin.prefix_join (by rw [Lib.N1_1.join_finish _ _ (hjoin u hu)]; exact hGBR)
  have hcut : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) := by
    intro u hu
    have h := hmono u 1 hu.1 hu.2 le_rfl
    rw [hX1] at h
    exact h
  have hstubC : I.stub.Prefix C := by
    have h := Lib.N10_9Fin.prefix_join (hjoin 1 (right_mem_Icc.2 zero_le_one))
    rw [hX1] at h
    exact h
  obtain ⟨x0, hx0, ex0⟩ := hstubC
  have hstubne : I.stub.start ≠ I.stub.finish ∨ 0 < x0 := by
    refine Or.inr (hx0.1.lt_of_ne fun h => ?_)
    -- a stub of one point would make the old map constant on its inner circle
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  have hx0pos : 0 < x0 := by
    refine hx0.1.lt_of_ne fun h => ?_
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  obtain ⟨x1, hx1, ex1⟩ := hcut T ⟨hT.1, hT.2.le⟩
  have hfinC : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) → (C.part 0 x).finish = M u :=
    fun x u hu h => by rw [h]; exact hfin u hu
  -- the stub is a strict part of the lengthened stub
  have h01 : x0 < x1 := by
    have h1 : I.stub.finish ≠ pole := fun h => by
      have h2 : I.stub.finish ∈ I.stub.trace := Lib.N8_2Arc.finish_mem_trace I.stub
      exact pole_notin_region I hI (h ▸ hstubreg h2)
    obtain ⟨u, hu, hne⟩ := hmoves (T / 2) T (by linarith [hT.1]) (by linarith [hT.1]) hT.2.le _ h1
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith [hT.1]) hu.1
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.2.trans hT.2.le⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨hu0, hu1.2⟩
    have hx0x : x0 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx0 hx ?_
      rw [ex0, ex]
      have h := Lib.N10_9Fin.prefix_join (hjoin u hu1)
      exact h
    have hxx1 : x ≤ x1 := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx hx1 ?_
      rw [ex, ex1]
      exact hmono u T hu0 hu.2 hT.2.le
    refine lt_of_lt_of_le (hx0x.lt_of_ne fun h => hne ?_) hxx1
    have h2 : C.part 0 x0 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2, ex0]
  -- and the lengthened stub a strict part of the whole
  have h12 : x1 < 1 := by
    have hT1 : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
    obtain ⟨u, hu, hne⟩ := hmoves T 1 hT.1.le hT.2 le_rfl (M T) (hMfin T hT1)
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le.trans hu.1, hu.2⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨lt_of_lt_of_le hT.1 hu.1, hu.2⟩
    have hx1x : x1 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx1 hx ?_
      rw [ex1, ex]
      exact hmono T u hT.1 hu.1 hu.2
    refine lt_of_lt_of_le (hx1x.lt_of_ne fun h => hne ?_) hx.2
    have h2 : C.part 0 x1 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2]
    exact hfinC x1 T hT1 ex1
  have hx1pos : 0 < x1 := hx0pos.trans h01
  obtain ⟨s0, s1, hs01, -, es0, es1⟩ := ray_cut hg t'' hCne ⟨hx0pos, hx0.2⟩ ⟨hx1pos, hx1.2⟩ h01
  obtain ⟨s1', s2, hs12, hs2, es1', es2⟩ := ray_cut hg t'' hCne ⟨hx1pos, hx1.2⟩ ⟨one_pos, le_rfl⟩ h12
  have hs11 : s1 = s1' := ray_time hg (es1.symm.trans es1')
  have hIt : I.time = s0 := ray_time hg (hst.symm.trans (ex0.symm.trans es0))
  have hXT : stubAfter I (A.part 0 T) = e.prefixTo s1 := ex1.symm.trans es1
  refine ⟨s1, by rw [gt_iff_lt, hIt]; exact hs01, ⟨e, hg, hXT, t'', ?_, h''⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hs11]; exact lt_of_lt_of_le hs12 hs2
  · exact Lib.N10_9Fin.prefix_join (hjoin T ⟨hT.1.le, hT.2.le⟩)
  · intro h
    have h1 : I.time = s1 := ray_time hg (hst.symm.trans (h.trans hXT))
    rw [hIt] at h1
    exact (ne_of_lt hs01) h1
  · show (I.stub.join ((B T).map G)).finish = I.logPoint (value (A.part 0 T).finish)
    rw [Lib.N1_1.join_finish _ _ (hjoin T ⟨hT.1.le, hT.2.le⟩),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA T ⟨hT.1.le, hT.2.le⟩) hfc]
    rfl


/-- PIECE map. `I.map ∘ g` is the ring map of the new cut (with `g 1 = 1` it keeps the normalisation at the outer edge). -/
theorem piece_map (I J : AnnularCut) (K : Set ℂ) (g : ℂ → ℂ) (hI : I.marked) (ho : J.outer = I.outer)
    (hs : 0 < J.modulus) (hK : closedBall 0 (q I) ⊆ K) (hKc : IsCompact K) (hKs : K ⊆ ball 0 1)
    (hg : ClosedRing K J.modulus g) (hr : J.region = I.map '' (pt '' (ball 0 1 \ K))) :
    Extended J.map (pt '' AnnularCut.ring J.modulus) J.region ∧
      (∀ z ∈ cAnn (Real.exp (-J.modulus)), J.map (pt z) = I.map (pt (g z))) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), J.map z = pole := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  set m := I.modulus with hmdef
  set s := J.modulus with hsdef
  set r := Real.exp (-s) with hr'
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr', Real.exp_lt_one_iff]; linarith
  have hqdef : q I = Real.exp (-m) := rfl
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [hqdef, Real.exp_lt_one_iff]; linarith
  have hringI : AnnularCut.ring m = Ann (q I) 1 := rfl
  have hringJ : AnnularCut.ring s = Ann r 1 := rfl
  have hgring : MapsTo g (Ann r 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcsub : ∀ a : ℝ, closure (Ann a 1) ⊆ cAnn a := fun a => closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn r) (cAnn (q I)) := by
    intro z hz
    exact hcsub _ (hgring.closure_of_continuousOn (hg.cont.mono (hcsub r))
      (Lib.GrownRing.subset_closure_ann hr0 hr1 hz))
  set F : ℂ → Sph := fun z => I.map (pt z) with hF
  have hIcl : closure (pt '' AnnularCut.ring m) = pt '' cAnn (q I) := closure_pt_ann hq0 hq1
  have hFc : ContinuousOn F (cAnn (q I)) := by
    have h1 := hext.2
    rw [hIcl] at h1
    exact h1.comp OnePoint.continuous_coe.continuousOn (mapsTo_image _ _)
  have hFreg : ∀ z ∈ Ann (q I) 1, F z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hnp := pole_notin_region I hI
  have hFfin : ∀ z ∈ Ann (q I) 1, F z ≠ pole := fun z hz h => hnp (h ▸ (hFreg z hz).1)
  have hFinj : InjOn F (Ann (q I) 1) := fun x hx y hy h =>
    OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h)
  have hFd : DifferentiableOn ℂ (fun z => value (F z)) (Ann (q I) 1) := fun z hz =>
    (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hFfin z hz)).differentiableWithinAt
  set F0 : ℂ → Sph := fun z => F (g z) with hF0
  have hF0c : ContinuousOn F0 (cAnn r) := hFc.comp hg.cont hgcl
  have hF0inj : InjOn F0 (Ann r 1) := hFinj.comp hg.bij.injOn hgring
  have hF0fin : ∀ z ∈ Ann r 1, F0 z ≠ pole := fun z hz => hFfin _ (hgring hz)
  have hF0d : DifferentiableOn ℂ (fun z => value (F0 z)) (Ann r 1) := hFd.comp hg.diff hgring
  set f0 : SphereMap := fun p => if p ∈ pt '' cAnn r then F0 (value p) else pole with hf0
  have hptc : ∀ z ∈ cAnn r, f0 (pt z) = F0 z := by
    intro z hz
    rw [hf0]
    exact if_pos (mem_image_of_mem pt hz)
  have hsubc : Ann r 1 ⊆ cAnn r := fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hJcl : closure (pt '' AnnularCut.ring s) = pt '' cAnn r := closure_pt_ann hr0 hr1
  have himage : f0 '' (pt '' Ann r 1) = J.region := by
    rw [hr, image_image]
    have h1 : (fun z => f0 (pt z)) '' Ann r 1 = F0 '' Ann r 1 := image_congr fun z hz => hptc z (hsubc hz)
    rw [h1, image_image]
    show (fun z => F (g z)) '' Ann r 1 = F '' (ball 0 1 \ K)
    rw [← hg.bij.image_eq, image_image]
  have hfc : ContinuousOn f0 (closure (pt '' AnnularCut.ring s)) := by
    rw [hJcl]
    have h1 : ContinuousOn (fun p => F0 (value p)) (pt '' cAnn r) := by
      refine hF0c.comp (fun p hp => ?_) ?_
      · obtain ⟨z, hz, rfl⟩ := hp
        exact (Lib.GrownTip.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt
      · rintro p ⟨z, hz, rfl⟩
        exact hz
    exact h1.congr fun p hp => by rw [hf0]; exact if_pos hp
  have hpre : IsPreconnected (Ann r 1) := Lib.RingGrowth.isPreconnected_ann hr0.le
  have hne : (Ann r 1).Nonempty := (Lib.GrownTip.ann_nontrivial hr0 hr1).nonempty
  have hUreg : IsRegion (pt '' AnnularCut.ring s) :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (Lib.RingGrowth.isOpen_ann r 1),
      hne.image pt, hpre.image pt OnePoint.continuous_coe.continuousOn⟩
  have hVreg : IsRegion J.region := by
    refine ⟨?_, ?_⟩
    · have h1 : J.region = pt '' ((fun z => value (F0 z)) '' Ann r 1) := by
        rw [← himage, image_image, image_image]
        refine image_congr fun z hz => ?_
        rw [hptc z (hsubc hz), Lib.GrownTip.pt_value (hF0fin z hz)]
      rw [h1]
      exact OnePoint.isOpenEmbedding_coe.isOpenMap _
        (Lib.GrownTip.open_of_inj hr0 hr1 hF0d (fun x hx y hy h => hF0inj hx hy (by
          rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
          exact congrArg pt h)) _ Subset.rfl (Lib.RingGrowth.isOpen_ann r 1))
    · rw [← himage]
      exact ⟨(hne.image pt).image f0, (hUreg.2.isPreconnected).image f0 (hfc.mono subset_closure)⟩
  have hf0ext : Extended f0 (pt '' AnnularCut.ring s) J.region := by
    refine ⟨⟨hUreg, hVreg, ?_, hfc.mono subset_closure, ?_⟩, hfc⟩
    · refine ⟨fun p hp => himage ▸ mem_image_of_mem f0 hp, ?_, fun p hp => himage.symm ▸ hp⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
      rw [hptc x (hsubc hx), hptc y (hsubc hy)] at h
      rw [hF0inj hx hy h]
    · rintro z ⟨w, hw, e⟩ -
      obtain rfl : w = z := OnePoint.coe_injective e
      have h1 : localCoord f0 =ᶠ[𝓝 w] fun z => value (F0 z) :=
        ((Lib.RingGrowth.isOpen_ann r 1).eventually_mem hw).mono fun x hx => by
          show value (f0 (pt x)) = value (F0 x)
          rw [hptc x (hsubc hx)]
      exact (hF0d.differentiableAt ((Lib.RingGrowth.isOpen_ann r 1).mem_nhds hw)).congr_of_eventuallyEq h1
  -- the normalisation
  set E : SphereMap := InverseOn I.outer.diskChart disc with hE
  have hopenS : J.openStrip = {w : ℂ | w.re ∈ Ioo 0 s} := rfl
  have h1cA : (1 : ℂ) ∈ cAnn r := ⟨by rw [norm_one]; exact hr1.le, by rw [norm_one]⟩
  have hexpJ : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann r 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h, hr']; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have hval : ∀ p : Sph, p ≠ pole → localCoord E (value p) = value (E p) := fun p hp => by
    show value (E (pt (value p))) = value (E p)
    rw [Lib.GrownTip.pt_value hp]
  have hread := fun (ι : Type) (l : Filter ι) (v : ι → ℂ) (θ a : ℝ) =>
    read_outer I hI l v θ a
  have hfit1 : Tendsto I.diskLog (𝓝[I.openStrip] ((m : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero]
    exact hfit.1
  have hg0 : Tendsto (fun w : ℂ => g (Complex.exp (w - (s : ℂ)))) (𝓝[J.openStrip] (s : ℂ)) (𝓝 (cis 0)) := by
    have h0 : cis 0 = g 1 := by rw [hg.one]; simp [cis]
    rw [h0]
    have h1 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[J.openStrip] (s : ℂ)) (𝓝[cAnn r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hsubc (hexpJ w hw)⟩
      have h2 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 (s : ℂ)) (𝓝 (Complex.exp ((s : ℂ) - s))) :=
        (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
      rw [sub_self, Complex.exp_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    exact (hg.cont 1 h1cA).tendsto.comp h1
  have hnorm0 : Tendsto (fun w : ℂ => localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ)))))))
      (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) := by
    have h1 := hread ℂ (𝓝[J.openStrip] (s : ℂ)) (fun w => g (Complex.exp (w - (s : ℂ)))) 0 0
      (eventually_nhdsWithin_of_forall fun w hw => hgring (hexpJ w hw)) hg0 hfit1
    have h0 : cis 0 = 1 := by simp [cis]
    rw [h0] at h1
    refine h1.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have hz := hexpJ w hw
    show value (E (F0 (Complex.exp (w - (s : ℂ))))) = localCoord E (value (f0 (pt (Complex.exp (w - (s : ℂ))))))
    rw [hptc _ (hsubc hz), hval _ (hF0fin _ hz)]
  have hpole0 : ∀ z ∉ closure (pt '' AnnularCut.ring s), f0 z = pole := by
    intro z hz
    rw [hJcl] at hz
    exact if_neg hz
  set f : SphereMap := J.map with hfdef
  set P : SphereMap → Prop := fun f => Extended f (pt '' AnnularCut.ring J.modulus) J.region ∧
    Tendsto (fun w => localCoord (InverseOn J.outer.diskChart disc)
      (value (f (pt (Complex.exp (w - (J.modulus : ℂ)))))))
      (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring J.modulus), f z = pole with hP
  have hex : ∃ f, P f := ⟨f0, hf0ext, by rw [ho]; exact hnorm0, hpole0⟩
  have hspec0 : P f := Classical.epsilon_spec hex
  have hspec : Extended f (pt '' AnnularCut.ring s) J.region ∧
      Tendsto (fun w : ℂ => localCoord E (value (f (pt (Complex.exp (w - (s : ℂ)))))))
        (𝓝[J.openStrip] (s : ℂ)) (𝓝 1) ∧
      ∀ z ∉ closure (pt '' AnnularCut.ring s), f z = pole := by
    refine ⟨hspec0.1, ?_, hspec0.2.2⟩
    have h := hspec0.2.1
    rw [ho] at h
    exact h
  obtain ⟨hfext, hfnorm, hfpole⟩ := hspec
  -- uniqueness
  have hfbij : BijOn f (pt '' Ann r 1) J.region := hfext.1.2.2.1
  set G : ℂ → ℂ := fun z => value (F0 z) with hG
  have hGinj : InjOn G (Ann r 1) := fun x hx y hy h => hF0inj hx hy (by
    rw [← Lib.GrownTip.pt_value (hF0fin x hx), ← Lib.GrownTip.pt_value (hF0fin y hy)]
    exact congrArg pt h)
  have hfm : ∀ z ∈ Ann r 1, ∃ x ∈ Ann r 1, f (pt z) = F0 x := by
    intro z hz
    have h1 := hfbij.mapsTo (mem_image_of_mem pt hz)
    rw [← himage] at h1
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    exact ⟨x, hx, by rw [← e, hptc x (hsubc hx)]⟩
  have hffin : ∀ z ∈ Ann r 1, f (pt z) ≠ pole := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    rw [e]; exact hF0fin x hx
  set h : ℂ → ℂ := fun z => Function.invFunOn G (Ann r 1) (value (f (pt z))) with hh
  have hhF : ∀ z ∈ Ann r 1, h z ∈ Ann r 1 ∧ F0 (h z) = f (pt z) := by
    intro z hz
    obtain ⟨x, hx, e⟩ := hfm z hz
    have h1 : h z = x := by
      show Function.invFunOn G (Ann r 1) (value (f (pt z))) = x
      rw [e]
      exact hGinj.leftInvOn_invFunOn hx
    rw [h1]
    exact ⟨hx, e.symm⟩
  have hhb : BijOn h (Ann r 1) (Ann r 1) := by
    refine ⟨fun z hz => (hhF z hz).1, fun x hx y hy e => ?_, fun y hy => ?_⟩
    · have h1 : f (pt x) = f (pt y) := by rw [← (hhF x hx).2, ← (hhF y hy).2, e]
      exact OnePoint.coe_injective (hfbij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ h1)
    · have h1 : F0 y ∈ J.region := by
        rw [← himage]
        exact ⟨pt y, mem_image_of_mem pt hy, hptc y (hsubc hy)⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hfbij.surjOn h1
      refine ⟨x, hx, hF0inj (hhF x hx).1 hy ?_⟩
      rw [(hhF x hx).2, e]
  have hhd : DifferentiableOn ℂ h (Ann r 1) := by
    have hGb : BijOn G (Ann r 1) (G '' Ann r 1) := hGinj.bijOn_image
    have hk := Lib.RingGrowth.differentiableOn_inv (Lib.RingGrowth.isOpen_ann r 1) hF0d hGb
    have hfd : DifferentiableOn ℂ (fun z => value (f (pt z))) (Ann r 1) := fun z hz =>
      (hfext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hffin z hz)).differentiableWithinAt
    refine hk.comp hfd fun z hz => ?_
    obtain ⟨x, hx, e⟩ := hfm z hz
    exact ⟨x, hx, by show value (F0 x) = value (f (pt z)); rw [e]⟩
  set zs : ℕ → ℂ := fun n => ((Real.exp (-(s / ((n : ℝ) + 2))) : ℝ) : ℂ) with hzs
  set ws : ℕ → ℂ := fun n => ((s - s / ((n : ℝ) + 2) : ℝ) : ℂ) with hws
  have hsn : ∀ n : ℕ, 0 < s / ((n : ℝ) + 2) ∧ s / ((n : ℝ) + 2) < s := fun n =>
    ⟨div_pos hs (by positivity), div_lt_self hs (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)⟩
  have hsn0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hwsS : ∀ n, (ws n).re ∈ Ioo 0 s := fun n => by
    simp only [hws, Complex.ofReal_re]
    exact ⟨by linarith [(hsn n).2], by linarith [(hsn n).1]⟩
  have hzsw : ∀ n, Complex.exp (ws n - (s : ℂ)) = zs n := fun n => by
    simp only [hws, hzs, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hzsA : ∀ n, zs n ∈ Ann r 1 := fun n => hzsw n ▸ hexpJ _ (hwsS n)
  have hzsn : ∀ n, ‖zs n‖ = Real.exp (-(s / ((n : ℝ) + 2))) := fun n => by
    simp only [hzs, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hzs1 : Tendsto (fun n => ‖zs n‖) atTop (𝓝 1) := by
    simp only [hzsn]
    have h1 := (Real.continuous_exp.tendsto _).comp hsn0.neg
    rwa [neg_zero, Real.exp_zero] at h1
  have hfz : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 1) := by
    have h1 : Tendsto ws atTop (𝓝[J.openStrip] (s : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hwsS⟩
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp (hsn0.const_sub s)
      rwa [sub_zero] at h2
    refine (hfnorm.comp h1).congr fun n => ?_
    show localCoord E (value (f (pt (Complex.exp (ws n - (s : ℂ)))))) = value (E (F0 (h (zs n))))
    rw [hzsw, (hhF _ (hzsA n)).2, hval _ (hffin _ (hzsA n))]
  -- `h` keeps the outer edge
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hEreg : ∀ p ∈ I.outer.region, ContinuousAt (fun p => value (E p)) p ∧ ‖value (E p)‖ < 1 :=
    chart_inv I hI
  have hfill : I.stub.trace ⊆ I.outer.region := fun p hp =>
    hI.2.1 (fun h => connectedComponentIn_subset _ _ h hp)
  have hFout : ∀ x ∈ cAnn (q I), ‖x‖ < 1 → F x ∈ I.outer.region := by
    intro x hx hx1
    rcases hx.1.lt_or_eq with h1 | h1
    · exact (hFreg x ⟨h1, hx1⟩).1
    · exact hfill (piece_edge I hI x h1.symm)
  have hh1 : Tendsto (fun n => ‖h (zs n)‖) atTop (𝓝 1) := by
    rw [tendsto_order]
    refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (hhF _ (hzsA n)).1.2.trans hb⟩
    by_contra hcon
    have hfreq : ∃ᶠ n in atTop, ‖h (zs n)‖ ≤ b := (not_eventually.1 hcon).mono fun n hn => not_lt.1 hn
    obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop hfreq
    set T : Set ℂ := cAnn r ∩ closedBall 0 b with hT
    have hTc : IsCompact T := (isCompact_closedBall (0 : ℂ) b).inter_left
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    obtain ⟨x, hx, ψ, hψ, hxt⟩ := hTc.tendsto_subseq (x := fun n => h (zs (φ n)))
      (fun n => ⟨hsubc (hhF _ (hzsA _)).1, mem_closedBall_zero_iff.2 (hφb n)⟩)
    have hxb : ‖x‖ < 1 := (mem_closedBall_zero_iff.1 hx.2).trans_lt hb
    have hgx1 : ‖g x‖ < 1 := by
      rcases hx.1.1.lt_or_eq with h1 | h1
      · exact (hgring ⟨h1, hxb⟩).2
      · exact mem_ball_zero_iff.1 (hKs (Lib.GrownTip.inner_to_hull hr0 hr1 hKc hg.cont hg.diff hg.bij
          hg.edge h1.symm).1)
    have hp := hFout (g x) (hgcl hx.1) hgx1
    have h1 : Tendsto (fun n => F0 (h (zs (φ (ψ n))))) atTop (𝓝 (F0 x)) :=
      (hF0c x hx.1).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hxt, Eventually.of_forall fun n => hsubc (hhF _ (hzsA _)).1⟩)
    have h2 := (hEreg _ hp).1.tendsto.comp h1
    have h3 : Tendsto (fun n => value (E (F0 (h (zs (φ (ψ n))))))) atTop (𝓝 1) :=
      hfz.comp (hφ.comp hψ).tendsto_atTop
    have h4 := tendsto_nhds_unique h2 h3
    have h5 := (hEreg _ hp).2
    change value (E (F0 x)) = 1 at h4
    change ‖value (E (F0 x))‖ < 1 at h5
    rw [h4, norm_one] at h5
    exact lt_irrefl _ h5
  obtain ⟨c, hc, hrot⟩ := Lib.GrownRigid.eq_rotation hr0 hr1 hhd hhb zs hzsA hzs1 hh1
  have hc1 : c = 1 := by
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 hc
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    suffices g c = 1 from hg.edge.injOn hcs h1s (this.trans hg.one.symm)
    have hgc1 : ‖g c‖ = 1 := mem_sphere_zero_iff_norm.1 (hg.edge.mapsTo hcs)
    set θ : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (g c)) with hθ
    have hθm : θ ∈ Ico 0 (2 * π) := by
      have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (g c))
      rwa [zero_add] at this
    have hcisθ : cis θ = g c := by
      have h1 := Complex.norm_mul_exp_arg_mul_I (g c)
      rw [hgc1, Complex.ofReal_one, one_mul] at h1
      have h2 : Complex.arg (g c) = θ + toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)) * (2 * π) := by
        rw [hθ, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
      have h3 : cis θ = Complex.exp (Complex.arg (g c) * Complex.I) := by
        rw [cis, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (g c)), ?_⟩
        have h4 := congrArg (fun x : ℝ => (x : ℂ)) h2
        push_cast at h4 ⊢
        linear_combination (-Complex.I) * h4
      rw [h3, h1]
    rcases hθm.1.eq_or_lt with h0 | h0
    · rw [← hcisθ, ← h0]; simp [cis]
    exfalso
    have hfull : θ ∈ Ioo 0 fullTurn := ⟨h0, hθm.2⟩
    obtain ⟨a, ha, hlim⟩ := hfit.2.2 θ hfull
    have hczs : ∀ n, c * zs n ∈ Ann r 1 := fun n => by
      have := hzsA n
      exact ⟨by rw [norm_mul, hc, one_mul]; exact this.1, by rw [norm_mul, hc, one_mul]; exact this.2⟩
    have hzsT : Tendsto zs atTop (𝓝 1) := by
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hzs1
      rw [Complex.ofReal_one] at h1
      refine h1.congr fun n => ?_
      show ((‖zs n‖ : ℝ) : ℂ) = zs n
      rw [hzsn]
    have hgt : Tendsto (fun n => g (c * zs n)) atTop (𝓝 (cis θ)) := by
      rw [hcisθ]
      have h1 : Tendsto (fun n => c * zs n) atTop (𝓝[cAnn r] c) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hsubc (hczs n)⟩
        simpa using hzsT.const_mul c
      exact (hg.cont c ⟨by rw [hc]; exact hr1.le, hc.le⟩).tendsto.comp h1
    have h1 := hread ℕ atTop (fun n => g (c * zs n)) θ a (Eventually.of_forall fun n => hgring (hczs n)) hgt hlim
    have h2 : Tendsto (fun n => value (E (F0 (h (zs n))))) atTop (𝓝 (cis a)) :=
      h1.congr fun n => by
        show value (E (F0 (c * zs n))) = value (E (F0 (h (zs n))))
        rw [hrot (hzsA n)]
    have h3 := tendsto_nhds_unique h2 hfz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h3
    have h4 : a = k * (2 * π) := by
      have h5 := congrArg Complex.im hk
      simpa using h5
    have ha' : a < 2 * π := ha.2
    have hk0 : (0 : ℝ) < k := by
      have := ha.1
      rw [h4] at this
      exact pos_of_mul_pos_left this (by positivity)
    have hk1 : (k : ℝ) < 1 := by
      rw [h4] at ha'
      nlinarith [Real.pi_pos]
    have h6 : (0 : ℤ) < k := by exact_mod_cast hk0
    have h7 : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  have hfring : EqOn f f0 (pt '' AnnularCut.ring s) := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Ann r 1 := hz
    rw [hptc z (hsubc hz'), ← (hhF z hz').2, hrot hz', hc1]
    simp
  have hfeq : EqOn f f0 (closure (pt '' AnnularCut.ring s)) :=
    hfring.of_subset_closure hfext.2 hfc subset_closure Subset.rfl
  refine ⟨hfext, fun z hz => ?_, hfpole⟩
  have h1 : pt z ∈ closure (pt '' AnnularCut.ring s) := by rw [hJcl]; exact mem_image_of_mem pt hz
  show f (pt z) = I.map (pt (g z))
  rw [hfeq h1, hptc z hz]


/-- PIECE region. The new fill lies in the outer region, and the new region is the image of the disc minus the hull. -/
theorem piece_region (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (ho : J.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T)) :
    J.fill ⊆ J.outer.region ∧ IsCompact J.fill ∧ J.region = I.map '' (pt '' (ball 0 1 \ hullAt I A T)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  obtain ⟨-, hαre, hαc, -, hfc⟩ := line_carried I A hI hA
  set G : Sph → Sph := I.logPoint ∘ value with hG
  set γ : ℝ → ℂ := lineProj I A with hγ
  set P0 : Set ℂ := closedBall 0 (q I) ∪ γ '' Icc 0 T with hP0
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hsurj : ∀ p ∈ I.region, ∃ y ∈ Ann (q I) 1, M y = p := by
    intro p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hext.1.2.2.1.surjOn hp
    exact ⟨y, hy, e⟩
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hMo : ∀ V ⊆ Ann (q I) 1, IsOpen V → IsOpen (M '' V) := by
    intro V hV hVo
    have h := Lib.GrownTip.open_of_inj hq0 hq1 hFd
      (fun x hx y hy h => hFi hx hy (by
        show M x = M y
        rw [← Lib.GrownTip.pt_value (hfinne x hx), ← Lib.GrownTip.pt_value (hfinne y hy)]; exact congrArg pt h)) V hV hVo
    have e : M '' V = pt '' ((fun y => value (M y)) '' V) := by
      rw [image_image]
      exact image_congr fun y hy => (Lib.GrownTip.pt_value (hfinne y (hV hy))).symm
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h
  -- the old stub and the new one
  set SI : Set Sph := I.stub.trace with hSI
  have hstubfill : SI ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : SI ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hBt : (A.part 0 T).trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hBA : (A.part 0 T).trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2.le)
  have hjoin : I.stub.finish = ((A.part 0 T).map G).start := by
    have hst' : (A.part 0 T).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hA.2.1
    rw [Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace A) hBA hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hJt : J.stub.trace = SI ∪ M '' (γ '' Icc 0 T) := by
    rw [hs]
    show (I.stub.join ((A.part 0 T).map G)).trace = _
    rw [Lib.N42_1JoinGeometry.trace_join hjoin, piece_trace_map _ G (hfc.mono hBA), hBt, image_image, image_image]
    rfl
  -- the line in the ring
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t _
    rw [hγ, lineProj, Complex.norm_exp]
    simp
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, q I ≤ ‖γ t‖ ∧ ‖γ t‖ < 1 := by
    intro t ht
    have h := hαre t ht
    rw [hγn t ht]
    refine ⟨?_, ?_⟩
    · rw [q]; exact Real.exp_le_exp.2 (by linarith [h.1])
    · rw [Real.exp_lt_one_iff]; linarith [h.2]
  have hγT : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2.le⟩
  have hγc : IsCompact (γ '' Icc 0 T) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    exact Complex.continuous_exp.comp_continuousOn
      ((hαc.mono fun t ht => hγT t ht).sub continuousOn_const)
  have hP0c : IsClosed P0 := isClosed_closedBall.union hγc.isClosed
  have hMγ : ∀ t ∈ Icc (0 : ℝ) 1, M (γ t) ∈ SI ∨ (M (γ t) ∈ I.region ∧ γ t ∈ Ann (q I) 1) := by
    intro t ht
    rcases (hγr t ht).1.lt_or_eq with h | h
    · exact Or.inr ⟨hFm ⟨h, (hγr t ht).2⟩, h, (hγr t ht).2⟩
    · exact Or.inl (piece_edge I hI _ h.symm)
  have hJsub : J.stub.trace ⊆ I.outer.region := by
    rw [hJt]
    refine union_subset hstubreg ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases hMγ t (hγT t ht) with h | h
    exacts [hstubreg h, h.1.1]
  have hJc : IsClosed J.stub.trace := (Lib.N19_2.isCompact_trace _).isClosed
  set CJ : Set Sph := connectedComponentIn J.stub.traceᶜ pole with hCJ
  have hpoleout : pole ∉ I.outer.region := pole_notin_region I hI
  have hpoleJ : pole ∈ CJ := mem_connectedComponentIn fun h => hpoleout (hJsub h)
  have hCJo : IsOpen CJ := hJc.isOpen_compl.connectedComponentIn
  have hCJJ : CJ ⊆ J.stub.traceᶜ := connectedComponentIn_subset _ _
  have hCJI : CJ ⊆ connectedComponentIn SIᶜ pole := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hpoleJ (hCJJ.trans ?_)
    exact compl_subset_compl.2 (hJt ▸ subset_union_left)
  -- the outside of the outer region lies in the new outer component
  have hAnnne : (Ann (q I) 1).Nonempty := by
    obtain ⟨x, hx, -⟩ := Lib.GrownTip.ann_nontrivial hq0 hq1
    exact ⟨x, hx⟩
  set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
  have hregP : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
  have h0P : pt 0 ∈ Pᶜ := by
    obtain ⟨y, hy⟩ := hAnnne
    have h : (connectedComponentIn Pᶜ (pt 0)).Nonempty := ⟨M y, hregP ▸ (hFm hy).1⟩
    exact connectedComponentIn_nonempty_iff.1 h
  have hPc : IsClosed P :=
    (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
  have hPconn : IsConnected P := by
    have htr : ∀ c : Curve, IsConnected c.trace := fun c =>
      (isConnected_Icc zero_le_one).image _ (Lib.N17_2Window.continuous_run c).continuousOn
    refine IsConnected.union ⟨pole, ?_, ?_⟩ (htr _) (htr _)
    · exact hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace _
    · exact hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace _
  have houtside : I.outer.regionᶜ ⊆ CJ := by
    have h1 : IsPreconnected I.outer.regionᶜ := by
      rw [hregP]; exact Lib.GrownTip.isPreconnected_compl_component hPconn hPc (pt 0) h0P
    exact h1.subset_connectedComponentIn hpoleout (compl_subset_compl.2 hJsub)
  have hfillsub : J.fill ⊆ J.outer.region := by
    rw [ho]
    intro p hp
    by_contra h
    exact hp (houtside h)
  have hfillc : IsCompact J.fill := hCJo.isClosed_compl.isCompact
  refine ⟨hfillsub, hfillc, ?_⟩
  have hJreg : J.region = I.outer.region ∩ CJ := by
    show J.outer.region \ CJᶜ = _
    rw [ho, diff_compl]
  have hH : ball (0 : ℂ) 1 \ hullAt I A T = Lib.RingGrowth.outer (ball 0 1) P0 := by
    show ball (0 : ℂ) 1 \ (ball 0 1 \ Lib.RingGrowth.outer (ball 0 1) P0) = _
    exact sdiff_sdiff_eq_self fun x hx => hx.1.1
  have hout : ∀ x ∈ ball (0 : ℂ) 1 \ P0, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcompsub : ∀ z, connectedComponentIn (ball (0 : ℂ) 1 \ P0) z ⊆ Ann (q I) 1 := fun z x hx =>
    hout x (connectedComponentIn_subset _ _ hx)
  have hMS : ∀ y ∈ ball (0 : ℂ) 1 \ P0, M y ∉ J.stub.trace := by
    intro y hy h
    have hyA := hout y hy
    have hMy : M y ∈ I.region := hFm hyA
    have hnS : M y ∉ SI := fun h => hMy.2 (hstubfill h)
    rw [hJt] at h
    rcases h with h | ⟨_, ⟨t, ht, rfl⟩, e⟩
    · exact hnS h
    rcases hMγ t (hγT t ht) with h | h
    · exact hnS (e ▸ h)
    · have h2 : γ t = y := hFi h.2 hyA e
      exact hy.2 (Or.inr ⟨t, ht, h2⟩)
  rw [hJreg, hH]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hpo, hpC⟩
    have hpreg : p ∈ I.region := ⟨hpo, fun h => h (hCJI hpC)⟩
    obtain ⟨z, hz, rfl⟩ := hsurj p hpreg
    refine ⟨pt z, ⟨z, ?_, rfl⟩, rfl⟩
    have hzP : z ∈ ball (0 : ℂ) 1 \ P0 := by
      refine ⟨mem_ball_zero_iff.2 hz.2, ?_⟩
      rintro (h | ⟨t, ht, e⟩)
      · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz.1)
      · exact hCJJ hpC (hJt ▸ Or.inr ⟨z, ⟨t, ht, e⟩, rfl⟩)
    refine ⟨hzP, fun C hC hCD hZC => ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZo : IsOpen Z := (isOpen_ball.sdiff hP0c).connectedComponentIn
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclC : closure Z ⊆ C := closure_minimal hZC hC.isClosed
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := hC.of_isClosed_subset isClosed_closure hclC
    have hMc : IsClosed (M '' closure Z) := (hclc.image_of_continuousOn (hFc.mono hclA)).isClosed
    have hclos : closure (M '' Z) ∩ CJ ⊆ M '' Z := by
      rintro x ⟨hx, hxC⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) hMc hx
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCD (hclC hy))
      have hynS : M y ∉ J.stub.trace := hCJJ hxC
      have hyq : q I < ‖y‖ := by
        refine (hclA hy).1.lt_of_ne fun h => hynS ?_
        rw [hJt]; exact Or.inl (piece_edge I hI y h.symm)
      have hyP : y ∈ ball (0 : ℂ) 1 \ P0 := by
        refine ⟨mem_ball_zero_iff.2 hy1, ?_⟩
        rintro (h | h)
        · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hyq)
        · exact hynS (hJt ▸ Or.inr ⟨y, h, rfl⟩)
      refine ⟨y, ?_, rfl⟩
      -- a component is closed in the open set
      have h1 : IsPreconnected (insert y Z) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
      exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hzZ)
        (insert_subset hyP (connectedComponentIn_subset _ _)) (mem_insert _ _)
    have hsubC : CJ ⊆ M '' Z := by
      have h := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hMo Z hZA hZo)
        (s := CJ) (by exact ⟨M z, hpC, z, hzZ, rfl⟩) (by exact hclos)
      exact h
    obtain ⟨y, hy, e⟩ := hsubC hpoleJ
    exact hfinne y (hZA hy) e
  · rintro _ ⟨_, ⟨z, ⟨hzP, hzC⟩, rfl⟩, rfl⟩
    have hzA := hout z hzP
    refine ⟨(hFm hzA).1, ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      isClosed_closure (hclA.trans fun x hx => mem_closedBall_zero_iff.2 hx.2)
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ closure Z, y ∉ ball (0 : ℂ) 1 := by
      by_contra h
      push Not at h
      exact hzC (closure Z) hclc h subset_closure
    have hy1' : ‖y‖ = 1 := le_antisymm (hclA hy).2 (not_lt.1 fun h => hy1 (mem_ball_zero_iff.2 h))
    have hMy : M y ∈ CJ := houtside (outer_out I hI y hy1')
    have hcl : M y ∈ closure (M '' Z) := by
      have h1 : ContinuousWithinAt M Z y := (hFc y (hclA hy)).mono (subset_closure.trans hclA)
      exact h1.mem_closure_image hy
    obtain ⟨p, hpC, hpZ⟩ := mem_closure_iff.1 hcl CJ hCJo hMy
    have hZS : M '' Z ⊆ J.stub.traceᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMS x (connectedComponentIn_subset _ _ hx)
    have hZpre : IsPreconnected (M '' Z) :=
      isPreconnected_connectedComponentIn.image _ (hFc.mono (subset_closure.trans hclA))
    have hU : IsPreconnected (CJ ∪ M '' Z) :=
      isPreconnected_connectedComponentIn.union p hpC hpZ hZpre
    exact hU.subset_connectedComponentIn (Or.inl hpoleJ) (union_subset hCJJ hZS)
      (Or.inr ⟨z, hzZ, rfl⟩)

/-- PIECE driver. The height `d` of the new inner edge at which the ray's own driver reads the tip is read by `Φ` at the
end of the line. (The ray goes on from that corner, and what it does next is the rest of the line.) -/
theorem piece_driver (I : AnnularCut) (A : Curve) (T s t' t'' : ℝ) (g Φ : ℂ → ℂ) (e : PlaneRay) (hI : I.marked)
    (hA : LineData I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : 0 < s) (hg : ClosedRing (hullAt I A T) s g)
    (hΦ : Lifted I g s Φ) (he : e.generated) (ht' : I.time < t') (h' : stubAfter I (A.part 0 T) = e.prefixTo t')
    (ht'' : t' < t'') (h'' : stubAfter I A = e.prefixTo t'') :
    ∃ d : ℝ, Φ (d * Complex.I) = value (A.part 0 T).finish ∧
      Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
        (𝓝 (cis (e.w t'))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hjoin : ∀ C : Curve, C.trace ⊆ A.trace → C.start = pt (I.driver * Complex.I) →
      I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
    intro C hC hst
    rw [Lib.N27_4.start_map_eq (Lib.N19_2.isCompact_trace A) hC hfc, hst]
    exact hI.2.2.2.2.2.1.symm
  set B := A.part 0 T with hB
  have hBt : B.trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hBA : B.trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2.le)
  have hBs : B.start = pt (I.driver * Complex.I) := by
    rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBf : value B.finish = α T := by rw [hB, Lib.N31_6.finish_part]
  have hZ : pt '' e.trace t' = I.stub.trace ∪ (fun u => I.map (pt (Complex.exp (α u - I.modulus)))) '' Icc 0 T := by
    rw [← Lib.N27_1.PrefixState.trace_prefixTo he t', ← h', stubAfter,
      Lib.N42_1JoinGeometry.trace_join (hjoin B hBA hBs), piece_trace_map B _ (hfc.mono hBA), hBt, image_image]
    rfl
  obtain ⟨j, hj, hjσ⟩ := piece_joined I A hfc (hjoin A Subset.rfl hAs)
  -- the old region
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hOc : IsPreconnected I.outer.regionᶜ := by
    set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
    have hreg : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
    have h0P : pt 0 ∈ Pᶜ := by
      obtain ⟨x, hx⟩ := hdisk.1.2.1.2.nonempty
      rw [hreg] at hx
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    have hPc : IsConnected P := by
      have h1 : pole ∈ I.outer.paths.1.trace := hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
      have h2 : pole ∈ I.outer.paths.2.trace := hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.2
      have h3 : ∀ c : Curve, IsConnected c.trace := fun c =>
        (isConnected_Icc zero_le_one).image _ (continuous_run c).continuousOn
      exact IsConnected.union ⟨pole, h1, h2⟩ (h3 _) (h3 _)
    have hPcl : IsClosed P :=
      (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
    rw [hreg]
    exact Lib.GrownTip.isPreconnected_compl_component hPc hPcl _ h0P
  have hS0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨e0, hg0, hst, -⟩ := hI.2.2.2.2.2.2.2.1
    rw [hst]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg0 _⟩
  have htip := Lib.GrownTip.exists_tip (m := I.modulus) (a := Real.exp (-s)) (T := T) (t' := t') (t'' := t'')
    (M := fun y => I.map (pt y)) (S := I.stub.trace) (O := I.outer.region) (α := α) (g := g) (e := e) (j := j)
    hm hr0 hr1 hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2 hdisk.1.2.1.1 (pole_notin_region I hI) hOc
    hS0 (hstubfill.trans hI.2.1)
    (fun y hy h => ((map_facts I hI).2.1 hy).2 (hstubfill h))
    (fun y hy => ((map_facts I hI).2.1 hy).1)
    (fun p hp hc => by
      have h1 : p ∈ I.region := ⟨hp, fun h => h hc⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      exact ⟨y, hy, e1⟩)
    (piece_edge I hI) (outer_out I hI) hαc hαre hαi hT (hull_at I A T hI hA hT).compact
    (hull_at I A T hI hA hT).sub hg.cont hg.diff hg.bij hg.edge he ht'' hZ (hj.trans h'')
    (fun u hu => hjσ ⟨u, hu⟩)
  obtain ⟨z0, hz0, hgz0, hlim⟩ := htip
  -- the height of the preimage of the tip
  set y : ℝ := Complex.arg z0 with hy
  have hyz : Complex.exp ((y : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0] at h1
    rw [sub_eq_add_neg, add_comm, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact h1
  have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have h2 := hΦ.eq _ hyS
  rw [hyz, hgz0] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  set τ : ℂ := (fullTurn : ℂ) * Complex.I with hτ
  have hτ2 : τ = 2 * (π : ℂ) * Complex.I := by rw [hτ, fullTurn]; push_cast; ring
  have hτre : ∀ (n : ℤ) (w : ℂ), (w + n * τ).re = w.re := fun n w => by
    rw [hτ2]; simp
  have hturn : ∀ (n : ℤ) (w : ℂ), w.re ∈ Icc 0 s → Φ (w + n * τ) = Φ w + n * τ := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h3 : w + ((n + 1 : ℤ) : ℂ) * τ = (w + ((n : ℤ) : ℂ) * τ) + τ := by push_cast; ring
      have h4 : (w + ((n : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((n : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      rw [h3, hτ, hΦ.turn _ h4, ← hτ, ih w hw]; push_cast; ring
    | pred n ih =>
      intro w hw
      have h4 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      have h3 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = w + ((-(n : ℤ) : ℤ) : ℂ) * τ := by push_cast; ring
      have h5 := hΦ.turn _ h4
      rw [← hτ, h3, ih w hw] at h5
      push_cast at h5 ⊢
      linear_combination -h5
  set d : ℝ := y - k * fullTurn with hd
  have hdy : (d : ℂ) * Complex.I + (k : ℂ) * τ = (y : ℂ) * Complex.I := by
    rw [hd, hτ]; push_cast; ring
  have hdre : ((d : ℂ) * Complex.I).re = 0 := by simp
  have htipd : Φ (d * Complex.I) = α T := by
    have h3 := hturn k (d * Complex.I) (by rw [hdre]; exact ⟨le_rfl, hs.le⟩)
    rw [hdy] at h3
    rw [← hτ2] at hk
    linear_combination hk - h3
  refine ⟨d, by rw [htipd, hBf], ?_⟩
  have hdz : Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    rw [← hyz, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    rw [← hτ2, ← hdy]; push_cast; ring
  have hmem : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann (Real.exp (-s)) 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have h3 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝[Ann (Real.exp (-s)) 1] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have h4 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 ((d : ℂ) * Complex.I))
        (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
    rw [hdz] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine (hlim.comp h3).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (InverseOn (e.inv t') disc (I.map (pt (g (Complex.exp (w - (s : ℂ)))))))
    = value (e.j t' (I.logPoint (Φ w)))
  have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
  show _ = value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))))
  rw [h5]
  rfl

/-- A shorter part of a ray's prefix that leaves the start is again a prefix of the ray. -/
lemma ray_cut' {e : PlaneRay} (hg : e.generated) (t x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1)
    (hne : ¬ (e.prefixTo t).trace ⊆ {pt 0}) : ∃ s ≤ t, (e.prefixTo t).part 0 x = e.prefixTo s := by
  set F : ℝ → Sph := fun x => if x ≤ 0 then pt 0 else pt (e.η (t + Real.log x)) with hFdef
  have hF : ContinuousOn F unitInterval := Lib.N27_1.PrefixState.continuousOn_prefixFun hg t
  have hc : e.prefixTo t = Curve.ofFun F := rfl
  set p : RawCurve := Lib.N5_2.rawOf F with hpdef
  have hp : ∀ u : unitInterval, p u = F u := fun u => Lib.N1_2.ofFun_spec hF u
  have hFnonpos : ∀ x : ℝ, x ≤ 0 → F x = pt 0 := fun x hx => if_pos hx
  have hF0 : F 0 = pt 0 := hFnonpos 0 le_rfl
  have hFpos : ∀ x : ℝ, 0 < x → F x = pt (e.η (t + Real.log x)) := fun x hx => if_neg (not_le.2 hx)
  have hL : 0 < Curve.clock p 1 := by
    refine (Lib.N4_3Rep.clock_nonneg p 1).lt_of_ne fun h => hne ?_
    have hconst : ∀ u : unitInterval, p u = pt 0 := by
      intro u
      have h1 : Curve.clock p 0 = Curve.clock p u :=
        le_antisymm (Lib.N4_3Rep.clock_mono p unitInterval.nonneg')
          (((Lib.N4_3Rep.clock_mono p unitInterval.le_one').trans h.ge).trans (Lib.N4_3Rep.clock_nonneg p 0))
      rw [← Lib.N4_3Rep.eq_of_clock_eq p unitInterval.nonneg' h1, hp]
      exact hF0
    rw [Lib.N27_1.PrefixState.trace_prefixTo hg t]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨s, hs, rfl⟩
    · rfl
    have h1 : Real.exp (s - t) ∈ unitInterval :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (sub_nonpos.2 hs)⟩
    have h2 := hconst ⟨_, h1⟩
    rw [hp] at h2
    change F (Real.exp (s - t)) = pt 0 at h2
    rw [hFpos _ (Real.exp_pos _), Real.log_exp, add_sub_cancel] at h2
    exact h2
  obtain ⟨U, hU⟩ := Lib.N4_3Rep.Phi_surj p hL ⟨x, hx.1.le, hx.2⟩
  have hUx : (Lib.N4_3Rep.Phi p U : ℝ) = x := congrArg Subtype.val hU
  have hU0 : 0 < (U : ℝ) := by
    rcases U.2.1.lt_or_eq with h | h
    · exact h
    · have h0 : U = 0 := Subtype.ext h.symm
      rw [h0, Lib.N4_3Rep.Phi_zero p hL] at hUx
      exact absurd hUx (ne_of_lt hx.1)
  refine ⟨t + Real.log U, by linarith [Real.log_nonpos hU0.le U.2.2], ?_⟩
  rw [hc, ← hUx, Lib.N1_1J.part0_Phi hF hL U (hUx ▸ hx.1)]
  show Curve.ofFun (fun y => F (U * y)) =
    Curve.ofFun fun y => if y ≤ 0 then pt 0 else pt (e.η (t + Real.log U + Real.log y))
  congr 1
  funext y
  by_cases hy : y ≤ 0
  · rw [if_pos hy]
    exact hFnonpos _ (mul_nonpos_of_nonneg_of_nonpos hU0.le hy)
  · have hy' : 0 < y := lt_of_not_ge hy
    rw [if_neg hy, hFpos ((U : ℝ) * y) (mul_pos hU0 hy'), Real.log_mul hU0.ne' hy'.ne', add_assoc]

/-- A point of the imaginary axis between the ends of a segment of the inner edge is on that segment. -/
lemma edge_mem {a b h : ℝ} (hh : h ∈ uIcc a b) :
    pt (h * Complex.I) ∈ ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
  rw [← segment_eq_uIcc, segment_eq_image'] at hh
  obtain ⟨t, ht, rfl⟩ := hh
  exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

/-- PIECE arms. With the tip read at the ray's own corner `d`, the force mark has a height `F` of `[d, d + 2π]` such that
the two parts of the new inner edge are read into the two sides of the slit. -/
theorem piece_arms (I : AnnularCut) (A : Curve) (T s : ℝ) (g Φ : ℂ → ℂ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    (hg : ClosedRing (hullAt I A T) s g) (hΦ : Lifted I g s Φ) (e : PlaneRay) (t' d : ℝ) (he : e.generated)
    (h' : stubAfter I (A.part 0 T) = e.prefixTo t') (htip : Φ (d * Complex.I) = value (A.part 0 T).finish)
    (hread : Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝 (cis (e.w t')))) :
    ∃ F : ℝ, F - d ∈ Icc 0 fullTurn ∧ Arms I (A.part 0 T) Φ d F := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  set β : ℝ → ℂ := fun u => Complex.exp (α u - I.modulus) with hβ
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le⟩
  have hsubT : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2.le
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((A.part 0 u).map G).start := by
    intro u hu
    have hst' : (A.part 0 u).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).finish = M (β u) := by
    intro u hu
    show (I.stub.join ((A.part 0 u).map G)).finish = M (β u)
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu), Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M (β u)
    rw [Lib.N31_6.finish_part]
    rfl
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).trace
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u := by
    intro u hu
    rw [stubAfter, Lib.N42_1JoinGeometry.trace_join (hjoin u hu), piece_trace_map _ _ (hfc.mono (hBA u hu)),
      hBt u hu, image_image]
    rfl
  -- the points of the line
  have hβn : ∀ u, ‖β u‖ = Real.exp ((α u).re - I.modulus) := fun u => by
    simp only [hβ, Complex.norm_exp]; simp
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M (β u) ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · have hring : β u ∈ Ann (q I) 1 := by
        refine ⟨?_, ?_⟩
        · rw [hβn, q]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hβn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
      exact hfinne _ hring h
    · have hn : ‖β u‖ = q I := by rw [hβn, q, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 ∈ Icc (0 : ℝ) T, ∀ u2 ∈ Icc (0 : ℝ) T, u1 < u2 →
      ∃ u ∈ Icc u1 u2, M (β u) ≠ M (β u1) := by
    intro u1 h1 u2 h2 h12
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1.1 (h2.2.trans hT.2.le)
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc hFi hFd
      (fun y hy h => hfinne y hy h) h12 (hαc.mono hsub) (hαi.mono hsub) (fun u hu => hαre u (hsub hu))
      (hMfin u1 (hsubT h1)) h
  -- the stub is not a point
  have hstub0 : ¬ I.stub.trace ⊆ {pt 0} := by
    intro h1
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => h1 (piece_edge I hI y hy)
    set γ : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hγ
    have hγre : ∀ u : ℝ, (γ u).re = 0 := fun u => by simp [hγ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := γ) (T := 0) (τ := 1) (c := pt 0) hm
      hFc hFi hFd (fun y hy h => hfinne y hy h) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hγ] using this)
      (fun u _ => by rw [hγre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hγ]))
  -- every cut of the line up to `T` is a prefix of the given ray
  have hC : (e.prefixTo t').trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← h']; exact htr T hTI
  have hC0 : ¬ (e.prefixTo t').trace ⊆ {pt 0} := fun h =>
    hstub0 (subset_union_left.trans (hC ▸ h))
  have hpre : ∀ D : Curve, D.Prefix (e.prefixTo t') → ¬ D.trace ⊆ {pt 0} → ∃ s, D = e.prefixTo s := by
    rintro D ⟨x, hx, hxD⟩ hD0
    have hx0 : 0 < x := by
      refine hx.1.lt_of_ne fun h => hD0 ?_
      rw [← hxD, ← h, Lib.N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      have h3 : (e.prefixTo t').run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo he t'
      rw [h3]
    obtain ⟨s, -, hsx⟩ := ray_cut' he t' x ⟨hx0, hx.2⟩ hC0
    exact ⟨s, hxD.symm.trans hsx⟩
  have hcut : ∀ u ∈ Icc (0 : ℝ) T, ∃ s, pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
      pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hsubT hu
    have of : ∀ D : Curve, ∀ s, D = e.prefixTo s → D.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u →
        D.finish = M (β u) → pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
          pt (e.η s) = M (β u) := by
      intro D s h1 h2 h3
      rw [h1] at h2 h3
      rw [Lib.N27_1.PrefixState.trace_prefixTo he s] at h2
      rw [Lib.N27_1.PrefixState.finish_prefixTo he s] at h3
      exact ⟨h2, h3⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · -- the stub itself
      subst h0
      have h00 : I.stub.finish = M (β 0) := by
        have hα0 : α 0 = I.driver * Complex.I := by
          have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
          show value (A.run 0) = _
          rw [h1]; rfl
        rw [← hI.2.2.2.2.2.1]
        show I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus))) = I.map (pt (Complex.exp (α 0 - I.modulus)))
        rw [hα0]
      have hstub : I.stub.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
        show M (β 0) ∈ I.stub.trace
        rw [← h00]; exact Lib.N8_2Arc.finish_mem_trace I.stub
      obtain ⟨s0, hs0⟩ := hpre I.stub (by rw [← h']; exact Lib.N10_9Fin.prefix_join (hjoin T hTI)) hstub0
      obtain ⟨h1, h2⟩ := of I.stub s0 hs0 hstub h00
      exact ⟨s0, h1, h2, fun h => absurd h (ne_of_lt hT.1)⟩
    · have hpref : (stubAfter I (A.part 0 u)).Prefix (e.prefixTo t') := by
        rw [← h']
        rcases hu.2.eq_or_lt with h | huv'
        · rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
        set R : Curve := A.part u T with hR
        have hRA : R.trace ⊆ A.trace := by
          rw [hR, Lib.N15_1.trace_part A h0.le hu.2 hT.2.le]; exact image_mono (Icc_subset_Icc h0.le hT.2.le)
        have hBR : (A.part 0 u).finish = R.start := by
          rw [hR, Lib.N31_6.finish_part, Lib.N31_6.start_part]
        have hsplit : A.part 0 T = (A.part 0 u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' hT.2.le).symm
        have hGBR : ((A.part 0 u).map G).finish = (R.map G).start := by
          rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu1) hfc,
            Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
        have hsj : stubAfter I (A.part 0 T) = (stubAfter I (A.part 0 u)).join (R.map G) := by
          show I.stub.join ((A.part 0 T).map G) = (I.stub.join ((A.part 0 u).map G)).join (R.map G)
          rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu1) hRA hfc hBR,
            ← Lib.N8_2Arc.join_assoc (hjoin u hu1) hGBR]
        rw [hsj]
        exact Lib.N10_9Fin.prefix_join (by
          show (I.stub.join ((A.part 0 u).map G)).finish = _
          rw [Lib.N1_1.join_finish _ _ (hjoin u hu1)]; exact hGBR)
      obtain ⟨su, hsu⟩ := hpre _ hpref fun h => hstub0 (subset_union_left.trans (htr u hu1 ▸ h))
      obtain ⟨h1, h2⟩ := of _ su hsu (htr u hu1) (hfin u hu1)
      refine ⟨su, h1, h2, fun h => ray_time he ?_⟩
      rw [← hsu, h]; exact h'
  have hcut' : ∀ u : ℝ, ∃ s, u ∈ Icc (0 : ℝ) T → pt '' e.trace s
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧ pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u
    by_cases h : u ∈ Icc (0 : ℝ) T
    · obtain ⟨su, hsu⟩ := hcut u h; exact ⟨su, fun _ => hsu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hcut'
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.1.le
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.1.le
  have hσT : σ T = t' := (hσ T hTT).2.2 rfl
  have hK0 : pt '' e.trace (σ 0) = I.stub.trace := by
    rw [(hσ 0 h0T).1, Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    have h2 : M (β 0) = I.stub.finish := by
      rw [← hI.2.2.2.2.2.1]
      show I.map (pt (Complex.exp (value (A.run 0) - I.modulus))) = I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus)))
      rw [h1]; rfl
    rw [h2]; exact Lib.N8_2Arc.finish_mem_trace I.stub
  have hKt : pt '' e.trace t' = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← hσT]; exact (hσ T hTT).1
  -- the ring map of the grown hull
  set K0T : Set ℂ := closedBall 0 (q I) ∪ lineProj I A '' Icc 0 T with hK0T
  have hHK := hull_at I A T hI hA hT
  have hK0H : K0T ∩ ball 0 1 ⊆ hullAt I A T := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann (Real.exp (-s)) 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hcAc : ∀ r : ℝ, closure (Ann r 1) ⊆ cAnn r := fun r =>
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn (Real.exp (-s))) (cAnn (q I)) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hg.cont.mono (hcAc _)) (Lib.GrownRing.subset_closure_ann hr0 hr1 hz)
    exact hcAc _ h1
  set J : AnnularCut := { I with stub := stubAfter I (A.part 0 T) } with hJ
  have hJr := (piece_region I J A T hI hA hD hT rfl rfl).2.2
  have hU1 : MapsTo (fun z => M (g z)) (Ann (Real.exp (-s)) 1) (unboundedComp (e.trace t')) := by
    intro z hz
    have h1 : M (g z) ∈ J.region := by
      rw [hJr]; exact ⟨pt (g z), ⟨g z, hg.bij.mapsTo hz, rfl⟩, rfl⟩
    have h2 : M (g z) ∈ connectedComponentIn J.stub.traceᶜ pole := not_not.1 h1.2
    have h3 : J.stub.trace = pt '' e.trace t' := by
      show (stubAfter I (A.part 0 T)).trace = _
      rw [h', Lib.N27_1.PrefixState.trace_prefixTo he t']
    rw [h3] at h2
    exact h2
  have hβc : ContinuousOn (lineProj I A) (Icc 0 T) :=
    Complex.continuous_exp.comp_continuousOn ((hαc.mono hsubT).sub continuousOn_const)
  have hin1 : ∀ z : ℂ, ‖z‖ = Real.exp (-s) → M (g z) ∉ unboundedComp (e.trace t') := by
    intro z hz hU
    have hzc : z ∈ cAnn (Real.exp (-s)) := ⟨hz.ge, hz.le.trans hr1.le⟩
    obtain ⟨h1, h2⟩ := Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHK.sub h1, h3⟩
      have hK0Tc : IsClosed K0T :=
        isClosed_closedBall.union (isCompact_Icc.image_of_continuousOn hβc).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (Lib.GrownTip.comp_sub_fill hW h1 hwV)
    have h4 : M (g z) ∈ pt '' e.trace t' := by
      rw [hKt]
      rcases h3 with h3 | ⟨u, hu, h3⟩
      · refine Or.inl (piece_edge I hI _ (le_antisymm (mem_closedBall_zero_iff.1 h3) (hgcl hzc).1))
      · exact Or.inr ⟨u, hu, congrArg M h3⟩
    exact connectedComponentIn_subset _ _ hU h4
  -- the lift on the inner edge
  have hΦr : ∀ y : ℝ, (Φ (y * Complex.I)).re ∈ Ico 0 I.modulus := by
    intro y
    have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
      show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 := hΦ.eq _ hyS
    have hz : ‖Complex.exp ((y : ℂ) * Complex.I - s)‖ = Real.exp (-s) := by
      rw [Complex.norm_exp]; simp
    have h2 := (Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz).1
    have h3 := hgcl (show Complex.exp ((y : ℂ) * Complex.I - s) ∈ cAnn (Real.exp (-s)) from
      ⟨hz.ge, hz.le.trans hr1.le⟩)
    have h4 := mem_ball_zero_iff.1 (hHK.sub h2)
    have h5 : ‖g (Complex.exp ((y : ℂ) * Complex.I - s))‖ = Real.exp ((Φ (y * Complex.I)).re - I.modulus) := by
      rw [← h1, Complex.norm_exp]; simp
    rw [h5, Real.exp_lt_one_iff] at h4
    have h6 := h3.1
    rw [h5, q, Real.exp_le_exp] at h6
    exact ⟨by linarith, by linarith⟩
  have hread' : Tendsto (fun w => value (InverseOn (e.inv t') disc (M (g (Complex.exp (w - s))))))
      (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I)) (𝓝 (cis (e.w t'))) := by
    refine hread.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
    show value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ)))))) = _
    rw [h5]
    rfl
  have htip' : Φ (d * Complex.I) = α T := by
    rw [htip, Lib.N31_6.finish_part]
  have hα0 : α 0 = I.driver * Complex.I := by
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    show value (A.run 0) = _
    rw [h1]; rfl
  have hf : I.force - I.driver ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hsep
  obtain ⟨F, hF, h1, h2⟩ := Lib.N79_Arms.arms e he (σ 0) t' I.modulus s T I.driver I.force d M g Φ α σ hm hs hT.1
    hFc hFi hFd hfinne
    (fun z hz => by
      show M z ∈ connectedComponentIn (pt '' e.trace (σ 0))ᶜ pole
      rw [hK0]; exact not_not.1 (hFm hz).2)
    (fun z hz => by rw [hK0]; exact piece_edge I hI z hz)
    hg.cont hg.diff hg.bij.injOn hgring hgcl hU1 hin1 hΦ.cont (fun w hw => hΦ.eq w hw) hΦr hread' htip'
    (hαc.mono hsubT) (fun u hu => hαre u (hsubT hu)) hα0 rfl hσT
    (fun u hu => by rw [hK0]; exact (hσ u hu).1)
    (fun u hu => (hσ u hu).2.1) hmoves hf
  -- the two arms
  refine ⟨F, hF, ?_⟩
  set B := A.part 0 T with hB
  have hBs : B.start = pt (I.driver * Complex.I) := by rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBpt : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    intro p hp
    rw [hBt T hTI] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨α u, hpt u (hsubT hu)⟩
  have hBmem : ∀ u ∈ Icc (0 : ℝ) T, pt (α u) ∈ B.trace := fun u hu => by
    rw [hBt T hTI, ← hpt u (hsubT hu)]
    exact mem_image_of_mem _ hu
  have hdc : Continuous (deck 1) := by
    unfold deck; fun_prop
  have hdB : ContinuousOn (atInfinity (deck 1)) B.trace := contOn_atInf hdc hBpt
  have hj1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
    rw [hBs]; exact (edge_line _ _).2
  have hj2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
      = (AnnularCut.liftShift B 1).start := by
    rw [(edge_line _ _).2, AnnularCut.liftShift, Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace B)
      Subset.rfl hdB, hBs]
    show pt _ = pt (deck 1 (I.driver * Complex.I))
    congr 1
    unfold deck; push_cast; ring
  have hp1 : (I.pieces B true).1
      = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join B := rfl
  have hp2 : (I.pieces B true).2
      = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
        (AnnularCut.liftShift B 1) := rfl
  have ht1 := Lib.N42_1JoinGeometry.trace_join hj1
  have ht2 := Lib.N42_1JoinGeometry.trace_join hj2
  constructor
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp1, ht1]
    rcases h1 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · rw [h]; exact Or.inr (hBmem u hu)
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc' hx))
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp2, ht2]
    rcases h2 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · refine Or.inr ?_
      rw [AnnularCut.liftShift, trace_map' _ _ hdB]
      refine ⟨pt (α u), hBmem u hu, ?_⟩
      show pt (deck 1 (α u)) = pt (Φ (y * Complex.I))
      congr 1
      rw [h]; unfold deck fullTurn; push_cast; ring
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc hx))

/-! ### The modulus takes every smaller value -/

lemma ringMap_id {m : ℝ} (hm : 0 < m) : RingMap (closedBall 0 (Real.exp (-m))) m id := by
  have he : ball (0 : ℂ) 1 \ closedBall 0 (Real.exp (-m)) = Ann (Real.exp (-m)) 1 := by
    ext z
    simp [Ann, and_comm]
  refine ⟨hm, differentiableOn_id, ?_, fun ε hε => ⟨1 - ε, by linarith, fun z _ h => h⟩,
    fun ρ hρ => ⟨ρ, hρ, fun z _ h => h⟩⟩
  rw [he]
  exact bijOn_id _

lemma fill_disc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Lib.RingGrowth.fill (ball (0 : ℂ) 1) (closedBall 0 r) = closedBall 0 r := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have he : ball (0 : ℂ) 1 \ closedBall 0 r = Ann r 1 := by
    ext z
    simp [Ann, and_comm]
  have hout : ball (0 : ℂ) 1 \ closedBall 0 r ⊆ outer (ball 0 1) (closedBall 0 r) := by
    intro x hx
    refine ⟨hx, fun C hC hCs hcon => ?_⟩
    have hxA : x ∈ Ann r 1 := he ▸ hx
    have hfull : connectedComponentIn (ball (0 : ℂ) 1 \ closedBall 0 r) x = Ann r 1 := by
      rw [he]
      exact Subset.antisymm (connectedComponentIn_subset _ _)
        ((isPreconnected_ann hr0.le).subset_connectedComponentIn hxA Subset.rfl)
    rw [hfull] at hcon
    obtain ⟨ρ, -, hρ, hCρ⟩ := exists_radius hC hCs
    have hmax : max ρ r < 1 := max_lt hρ hr1
    set t : ℝ := (max ρ r + 1) / 2 with ht
    have hr_t : r < t := by rw [ht]; linarith [le_max_right ρ r]
    have ht1 : t < 1 := by rw [ht]; linarith
    have htC : (t : ℂ) ∈ C := by
      refine hcon ?_
      have : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; exact hr_t, by rw [this]; exact ht1⟩
    have := hCρ htC
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this
    rw [ht] at this
    linarith [le_max_left ρ r]
  refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨hsub hx, fun h => h.1.2 hx⟩
  by_contra hcx
  exact hx.2 (hout ⟨hx.1, hcx⟩)

lemma modulus_hits (I : AnnularCut) (hm : 0 < I.modulus) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) (P : Curve → Prop)
    (hlines : ∀ x < I.modulus, ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧ ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) :
    ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧ ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, RingMap (hullAt I A T) s f := by
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  -- a radius beyond which the modulus is below `s`
  set δ : ℝ := min (1 / 4) (Real.exp (-(2 * π ^ 2 / s) - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  set x : ℝ := I.modulus + Real.log (1 - δ / 2) with hx
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hx0 : x < I.modulus := by
    have : Real.log (1 - δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [hx]; linarith
  obtain ⟨A, hPA, hA, hD, t₀, ht₀, hxt⟩ := hlines x hx0
  refine ⟨A, hPA, hA, hD, ?_⟩
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  -- the time near the end
  have hend : ∃ t₁ ∈ Ioo (0 : ℝ) 1, 1 - δ < ‖lineProj I A t₁‖ := by
    have h1 : 1 - δ < ‖lineProj I A t₀‖ := by
      rw [hnorm]
      have : Real.log (1 - δ / 2) ≤ (value (A.run t₀)).re - I.modulus := by rw [hx] at hxt; linarith
      have := Real.exp_le_exp.2 this
      rw [Real.exp_log (by linarith)] at this
      linarith
    have hc : ContinuousOn (fun t => ‖lineProj I A t‖) (Icc 0 1) := hcont.norm
    have hmem : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht₀
    have hne : (𝓝[Ioo (0 : ℝ) 1] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have htd : Tendsto (fun t => ‖lineProj I A t‖) (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝 ‖lineProj I A t₀‖) :=
      (hc t₀ ht₀).mono Ioo_subset_Icc_self
    obtain ⟨t₁, h2, h3⟩ := ((htd.eventually_const_lt h1).and self_mem_nhdsWithin).exists
    exact ⟨t₁, h3, h2⟩
  obtain ⟨t₁, ht₁, hbig⟩ := hend
  -- the hulls
  set K0 : Set ℂ := closedBall 0 (q I) with hK0
  set K : ℝ → Set ℂ := fun t => hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 (lineProj I A) K (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) (hcont.mono Ico_subset_Icc_self)
    (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsubI : Icc (0 : ℝ) t₁ ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) t₁ → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) t₁
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hHull t (hsubI ht)).1
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ lineProj I A '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show Lib.RingGrowth.fill (ball 0 1) (K0 ∪ lineProj I A '' Icc 0 0) = K0
      rw [this]
      exact fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 ⟨le_rfl, ht₁.1.le⟩
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact ringMap_id hm
    have hH : Hull (K 0) := (hHull 0 ⟨le_rfl, zero_lt_one⟩).1
    exact le_antisymm (modulus_le hH h2 h1 Subset.rfl) (modulus_le hH h1 h2 Subset.rfl)
  have hm1 : m t₁ < s := by
    have hmem : lineProj I A t₁ ∈ K t₁ := (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).2
    have h1 : RingMap (K t₁) (m t₁) (f t₁) := hmf t₁ ⟨ht₁.1.le, le_rfl⟩
    have hlt1 : ‖lineProj I A t₁‖ < 1 := mem_ball_zero_iff.1 (hball t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
    have h2 := goalLength (K t₁) (m t₁) (f t₁) (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).1 h1 _ hmem (by linarith)
    have h3 : 2 * π ^ 2 / s < Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) := by
      have h4 : 2 * (1 - ‖lineProj I A t₁‖) < Real.exp (-(2 * π ^ 2 / s)) := by
        have h5 : δ ≤ Real.exp (-(2 * π ^ 2 / s) - 1) / 2 := min_le_right _ _
        have h6 : Real.exp (-(2 * π ^ 2 / s) - 1) < Real.exp (-(2 * π ^ 2 / s)) := Real.exp_lt_exp.2 (by linarith)
        linarith
      have h7 : 0 < 2 * (1 - ‖lineProj I A t₁‖) := by linarith
      have h8 := Real.log_lt_log h7 h4
      rw [Real.log_exp] at h8
      rw [one_div, Real.log_inv]
      linarith
    have h9 : 0 < 2 * π ^ 2 / s := div_pos (by positivity) hs.1
    by_contra hcon
    have h10 : s * (2 * π ^ 2 / s) < m t₁ * Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) :=
      mul_lt_mul' (not_lt.1 hcon) h3 h9.le h1.pos
    rw [mul_div_cancel₀ _ hs.1.ne'] at h10
    linarith
  have hmc : ContinuousOn m (Icc 0 t₁) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 t₁ ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
        have := goalLeft K 0 t h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI))
          (fun V hV hVc hVs hne hd => hpocket t ⟨h, ht.2.trans_lt ht₁.2⟩ V hV hVc hVs hne hd)
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 t₁ ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht.1
        have := goalRight K t t₁ h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI)) (hright t (hsubI ht)) m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Ioi t = ∅ := by
          rw [h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.2) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hself : ContinuousWithinAt m {t} t := continuousWithinAt_singleton
    refine ((hleft.union hr).union hself).mono fun u hu => ?_
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Or.inl ⟨hu, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hiv : s ∈ Ioo (m t₁) (m 0) := ⟨hm1, by rw [hm0]; exact hs.2⟩
  obtain ⟨T, hT, hTs⟩ := intermediate_value_Ioo' ht₁.1.le hmc hiv
  refine ⟨T, ⟨hT.1, hT.2.trans ht₁.2⟩, f T, ?_⟩
  have := hmf T ⟨hT.1.le, hT.2.le⟩
  rwa [hTs] at this

/-! ### The root -/

theorem grown_exists (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (P : Curve → Prop)
    (hlines : ∀ x < I.modulus, ∃ A : Curve, P A ∧ LineData I A ∧ Driven I A ∧
      ∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) :
    ∀ s ∈ Ioo 0 I.modulus, ∃ A J, P A ∧ I.growthCut A s J := by
  intro s hs
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨A, hPA, hA, hD, T, hT, f, hf⟩ := modulus_hits I hm s hs P hlines
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs.1 hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs.1 hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs.1 hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hD hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs.1 hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs.1]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.1.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.1.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs.1, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨A, J, hPA, rfl, hJm, rfl, ht', hpre, T, hT, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]

end IGBlueprint.QGrown
end
end

/-! ### ModulusAlong: part Fall -/
section



/-! ## Block Q: a growth cut is determined by (cut, line, level) (igc-c3)

Above this line: `board2/x2/Joint3.lean` (f8b9fec27be3), data sections (same definitions; the part already in `S77OrderedData` left out, `∂ R` spaced). `Driven` is the clause of
`board2/s4/QLinesRoot.lean`. Open pieces: `modulus_falls`, `tip_one`, `force_one`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.QGrow

open IGBlueprint

def Driven (I : AnnularCut) (A : Curve) : Prop :=
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧
    ∃ t > I.time, I.stub.join (A.map (I.logPoint ∘ value)) = e.prefixTo t

/-- what `lineBefore` says of the curve alone -/
def LineData (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- the cut after the piece `B` has the stub of `I` continued by `B` -/
def stubAfter (I : AnnularCut) (B : Curve) : Curve := I.stub.join (B.map (I.logPoint ∘ value))



/-- the two arm conditions of `grownAlong`, for the force mark `F` -/
def Arms (I J : AnnularCut) (B : Curve) (Φ : ℂ → ℂ) (F : ℝ) : Prop :=
  (∀ y ∈ Icc J.driver F, ∃ z, pt z ∈ (I.pieces B true).1.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)) ∧
    ∀ y ∈ Icc F (J.driver + fullTurn), ∃ z, pt z ∈ (I.pieces B true).2.trace ∧
      Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 z)


open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- The trace of the stub of a marked cut. -/
theorem stub_facts (I : AnnularCut) (hI : I.marked) : ∃ S : Set ℂ, I.stub.trace = pt '' S ∧ (0 : ℂ) ∈ S := by
  obtain ⟨e, hg, he⟩ := hI.2.2.2.2.2.2.2.1
  have hgeo := hg I.time
  refine ⟨e.trace I.time, ?_, mem_insert _ _⟩
  rw [he.1, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
    IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
  rfl

theorem pole_notin_outer (I : AnnularCut) (hI : I.marked) : pole ∉ I.outer.region := by
  intro h
  have h1 := connectedComponentIn_subset _ _ h
  apply h1
  left
  have hf := hI.1.1
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hf⟩

/-- The disk chart of the outer region in coordinates. -/
theorem chart_facts (I : AnnularCut) (hI : I.marked) :
    DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) ∧ InjOn (localCoord I.outer.diskChart) (ball 0 1) ∧
      localCoord I.outer.diskChart 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z)) ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region ∧
      (∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (localCoord I.outer.diskChart '' s)) := by
  have hg := hI.1
  have hu : IsUniformization I.outer.diskChart disc I.outer.region := hg.2.2.2.1.1
  have h0 : I.outer.diskChart (pt 0) = pt 0 := hg.2.2.1
  have hd : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => ⟨z, hz, rfl⟩
  have hm : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ hu.2.2.1.mapsTo (hd z hz))
  have hv : ∀ z ∈ ball (0 : ℂ) 1, I.outer.diskChart (pt z) = pt (localCoord I.outer.diskChart z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hm z hz)
    show _ = pt (value (I.outer.diskChart (pt z)))
    rw [← hw]
    rfl
  have hdiff : DifferentiableOn ℂ (localCoord I.outer.diskChart) (ball 0 1) := fun z hz =>
    (hu.2.2.2.2 z (hd z hz) (hm z hz)).differentiableWithinAt
  have hinj : InjOn (localCoord I.outer.diskChart) (ball 0 1) := by
    intro a ha b hb e
    have h1 : I.outer.diskChart (pt a) = I.outer.diskChart (pt b) := by rw [hv a ha, hv b hb, e]
    exact OnePoint.coe_injective (hu.2.2.1.injOn (hd a ha) (hd b hb) h1)
  have himg : pt '' (localCoord I.outer.diskChart '' ball 0 1) = I.outer.region := by
    rw [image_image, ← hu.2.2.1.image_eq]
    show _ = I.outer.diskChart '' (pt '' ball 0 1)
    rw [image_image]
    exact image_congr fun z hz => (hv z hz).symm
  refine ⟨hdiff, hinj, ?_, hv, himg, ?_⟩
  · show value (I.outer.diskChart (pt 0)) = 0
    rw [h0]
    rfl
  · intro s hs hso
    have han : AnalyticOnNhd ℂ (localCoord I.outer.diskChart) (ball 0 1) := hdiff.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have a : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have b : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      exact absurd (hinj a b ((hc 0 a).trans (hc _ b).symm)) (by norm_num)
    · exact h s hs hso

/-- The hole of a marked cut. -/
theorem hole_facts (I : AnnularCut) (hI : I.marked) :
    IsCompact (pt ⁻¹' I.fill) ∧ pt ⁻¹' I.fill ⊆ localCoord I.outer.diskChart '' ball 0 1 ∧ (pt ⁻¹' I.fill).Nonempty ∧
      pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) = I.region := by
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  have hfill := hI.2.1
  have hfc := hI.2.2.1
  have hpole : pole ∉ I.fill := fun h => pole_notin_outer I hI (hfill h)
  obtain ⟨S, hS, h0S⟩ := stub_facts I hI
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  refine ⟨?_, ?_, ⟨0, hsub (hS ▸ mem_image_of_mem _ h0S)⟩, ?_⟩
  · refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun p hp => ?_
    exact OnePoint.ne_infty_iff_exists.1 fun h => hpole ((show p = pole from h) ▸ hp)
  · intro z hz
    have := hfill hz
    rw [← himg] at this
    obtain ⟨w, hw, e⟩ := this
    exact OnePoint.coe_injective e ▸ hw
  · show _ = I.outer.region \ I.fill
    rw [← himg]
    ext p
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      exact ⟨mem_image_of_mem _ h1, h2⟩
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨z, ⟨hz, h2⟩, rfl⟩

/-- A point of the fill in the closure of the region lies on the stub. -/
theorem fill_closure (I : AnnularCut) (hI : I.marked) {x : ℂ} (hx : pt x ∈ I.fill)
    (hc : x ∈ closure (pt ⁻¹' I.region)) : pt x ∈ I.stub.trace := by
  by_contra h
  have hcl : IsClosed (pt ⁻¹' I.stub.trace) := ((IGBlueprint.Lib.N27_3Fin.isCompact_trace I.stub).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x h
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hc ε hε
  have hyb : y ∈ ball x ε := by rwa [mem_ball, dist_comm]
  have hy2 : pt y ∈ connectedComponentIn I.stub.traceᶜ pole := by
    by_contra h'
    exact hy.2 h'
  have hsub : pt '' ball x ε ⊆ I.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact hb hw
  have h1 : pt '' ball x ε ⊆ connectedComponentIn I.stub.traceᶜ (pt y) :=
    (((convex_ball x ε).isPreconnected).image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ hyb) hsub
  rw [← connectedComponentIn_eq hy2] at h1
  exact hx (h1 (mem_image_of_mem _ (mem_ball_self hε)))

/-- The map of the strip coordinate of a marked cut. -/
structure StripFacts (I : AnnularCut) : Prop where
  cont : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Icc 0 I.modulus}
  mem : ∀ w ∈ strip I.modulus, I.logPoint w ∈ I.region
  edge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace
  fin : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.logPoint w ≠ pole
  diff : DifferentiableOn ℂ (fun w => value (I.logPoint w)) (strip I.modulus)
  inj : ∀ w ∈ strip I.modulus, ∀ w' ∈ strip I.modulus,
    (value (I.logPoint w) = value (I.logPoint w') ↔ ∃ n : ℤ, w' = w + n * τ)
  per : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w
  surj : ∀ p ∈ I.region, ∃ w ∈ strip I.modulus, I.logPoint w = p

theorem strip_facts (I : AnnularCut) (hI : I.marked) : StripFacts I := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hfit := hI.2.2.2.2.2.2.2.2
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  set m := I.modulus with hmdef
  set g : ℂ → Sph := fun z => I.map (pt z) with hgdef
  have hring : AnnularCut.ring m = IGBlueprint.Lib.N79_1RingEdge.ring m := rfl
  have hrm : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hreg : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ∈ I.region := fun z hz => hext.1.2.2.1.mapsTo (hrm z hz)
  have hnp : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hreg z hz).1)
  have hgc : ContinuousOn g (closure (IGBlueprint.Lib.N79_1RingEdge.ring m)) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  have hgi : InjOn g (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro a ha b hb e
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) e)
  have hgim : g '' IGBlueprint.Lib.N79_1RingEdge.ring m
      = pt '' (localCoord I.outer.diskChart '' ball 0 1 \ pt ⁻¹' I.fill) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, hring, image_image]
  set G : ℂ → ℂ := fun z => value (g z) with hGdef
  have hgG : ∀ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hro : IsOpen (IGBlueprint.Lib.N79_1RingEdge.ring m) :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hGd : DifferentiableOn ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hrne : ∃ a ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, ∃ b ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, a ≠ b := by
    set r : ℝ := Real.exp (-(m / 2)) with hr
    have h1 : Real.exp (-m) < r := Real.exp_lt_exp.2 (by linarith)
    have h2 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h0 : 0 < r := Real.exp_pos _
    have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg h0.le]
    refine ⟨r, ⟨by rw [hn]; exact h1, by rw [hn]; exact h2⟩, -r,
      ⟨by rw [norm_neg, hn]; exact h1, by rw [norm_neg, hn]; exact h2⟩, fun e => ?_⟩
    have := congrArg re e
    simp at this
    linarith
  have hgo : ∀ s ⊆ IGBlueprint.Lib.N79_1RingEdge.ring m, IsOpen s → IsOpen (g '' s) := by
    intro s hs hso
    have e : g '' s = pt '' (G '' s) := by
      rw [image_image]; exact image_congr fun z hz => hgG z (hs hz)
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ ?_
    have han : AnalyticOnNhd ℂ G (IGBlueprint.Lib.N79_1RingEdge.ring m) := hGd.analyticOnNhd hro
    rcases han.is_constant_or_isOpen (isPreconnected_annulus (Real.exp_pos _).le) with ⟨c, hc⟩ | h
    · obtain ⟨a, ha, b, hb, hab⟩ := hrne
      exact absurd (hgi ha hb (by rw [hgG a ha, hgG b hb, hc a ha, hc b hb])) hab
    · exact h s hs hso
  -- the outer edge
  have hcl : ∀ w : ℂ, w.re ∈ Icc 0 m → w ∈ closure (strip m) := by
    intro w hw
    have e : strip m = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
    exact hw
  have hexp : ∀ w ∈ strip m, exp (w - m) ∈ IGBlueprint.Lib.N79_1RingEdge.ring m := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hexpc : ∀ w : ℂ, w.re ∈ Icc 0 m → exp (w - m) ∈ closure (IGBlueprint.Lib.N79_1RingEdge.ring m) := by
    intro w hw
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) (hcl w hw))
    exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hexp w hw) h1
  have hout : ∀ ρ < (1 : ℝ), ∀ r < (1 : ℝ), ∃ z ∈ IGBlueprint.Lib.N79_1RingEdge.ring m, r < ‖z‖ ∧
      g z ∈ pt '' (localCoord I.outer.diskChart '' {ζ : ℂ | ρ < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ρ hρ r hr
    have hne : (𝓝[strip m] (m : ℂ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      exact hcl _ (by simp [hm.le])
    have h1 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), ρ < ‖I.diskLog w‖ :=
      (hfit.1.norm).eventually (lt_mem_nhds (by rwa [norm_one]))
    have h2 : ∀ᶠ w in 𝓝[strip m] (m : ℂ), r < ‖exp (w - m)‖ := by
      have hc : Continuous fun w : ℂ => ‖exp (w - m)‖ :=
        (continuous_exp.comp (continuous_id.sub continuous_const)).norm
      refine nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds ?_))
      simpa using hr
    obtain ⟨w, ⟨a, b⟩, hw⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have hz := hexp w hw
    refine ⟨_, hz, b, ?_⟩
    have hp : g (exp (w - m)) ∈ I.outer.region := (hreg _ hz).1
    rw [← hDimg] at hp
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, e⟩ := hp
    have hch : I.outer.diskChart (pt ζ) = g (exp (w - m)) := (hDv ζ hζ).trans e
    have hinv : InverseOn I.outer.diskChart disc (g (exp (w - m))) = pt ζ := by
      have hex : ∃ x, x ∈ disc ∧ I.outer.diskChart x = g (exp (w - m)) := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
      have h3 := Classical.epsilon_spec hex
      exact (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    have hlog : I.diskLog w = ζ := by
      have e1 : pt (value (I.logPoint w)) = g (exp (w - m)) := (hgG _ hz).symm
      show value (InverseOn I.outer.diskChart disc (pt (value (I.logPoint w)))) = ζ
      rw [e1, hinv]
      rfl
    rw [hlog] at a
    exact ⟨_, ⟨ζ, ⟨a, by simpa using hζ⟩, rfl⟩, e⟩
  have hinner : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → g z ∈ I.stub.trace := by
    intro z hz
    obtain ⟨x, hx, e, hc⟩ := inner_to_hole hm (g := g) (D := localCoord I.outer.diskChart) (K := pt ⁻¹' I.fill)
      hDd.continuousOn hDi hDo hKc hKs hKn hgc hgi hgim hgo hout hz
    rw [e]
    refine fill_closure I hI hx (closure_mono ?_ hc)
    intro y hy
    show pt y ∈ I.region
    rw [← hKimg]
    exact mem_image_of_mem _ hy
  have hlp : ∀ w, I.logPoint w = g (exp (w - m)) := fun w => rfl
  have hedge : ∀ w : ℂ, w.re = 0 → I.logPoint w ∈ I.stub.trace := by
    intro w hw
    rw [hlp]
    refine hinner _ ?_
    rw [norm_exp]
    simp [hw]
  have hfin : ∀ w : ℂ, w.re ∈ Ico 0 m → I.logPoint w ≠ pole := by
    intro w hw h
    rcases hw.1.lt_or_eq with h0 | h0
    · exact hnp _ (hexp w ⟨h0, hw.2⟩) h
    · obtain ⟨S, hS, -⟩ := stub_facts I hI
      have := hedge w h0.symm
      rw [h, hS] at this
      obtain ⟨z, -, e⟩ := this
      exact OnePoint.coe_ne_infty z e
  have htau : ∀ n : ℤ, exp ((n : ℂ) * τ) = 1 := fun n => by
    rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]; exact exp_int_mul_two_pi_mul_I n
  have hper : ∀ (w : ℂ) (n : ℤ), I.logPoint (w + n * τ) = I.logPoint w := by
    intro w n
    rw [hlp, hlp, show w + n * τ - m = (w - m) + n * τ by ring, exp_add, htau, mul_one]
  refine ⟨?_, fun w hw => hreg _ (hexp w hw), hedge, hfin, ?_, ?_, hper, ?_⟩
  · have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    exact hgc.comp hc.continuousOn hexpc
  · have hc : Differentiable ℂ fun w : ℂ => exp (w - m) := (differentiable_id.sub_const _).cexp
    exact hGd.comp hc.differentiableOn hexp
  · intro w hw w' hw'
    constructor
    · intro e
      have h1 : g (exp (w - m)) = g (exp (w' - m)) := by
        rw [hgG _ (hexp w hw), hgG _ (hexp w' hw')]
        exact congrArg pt e
      have h2 := hgi (hexp w hw) (hexp w' hw') h1
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2.symm
      refine ⟨n, ?_⟩
      rw [show (τ : ℂ) = 2 * π * Complex.I from rfl]
      linear_combination hn
    · rintro ⟨n, rfl⟩
      rw [hper]
  · intro p hp
    have : p ∈ g '' IGBlueprint.Lib.N79_1RingEdge.ring m := by
      rw [hgim, hKimg]; exact hp
    obtain ⟨z, hz, rfl⟩ := this
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨log z + m, ⟨?_, ?_⟩, ?_⟩
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_lt_log (Real.exp_pos _) hz.1
      rw [Real.log_exp] at this
      linarith
    · rw [add_re, log_re, ofReal_re]
      have := Real.log_neg ((Real.exp_pos _).trans hz.1) hz.2
      linarith
    · rw [hlp, add_sub_cancel_right, exp_log hz0]

/-- The new strip read in the old one satisfies the hypotheses of the uniqueness lemmas. -/
theorem read_facts (I J : AnnularCut) (Φ : ℂ → ℂ) (hI : I.marked) (hJ : J.marked) (ho : J.outer = I.outer)
    (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) :
    Read I.modulus J.modulus (fun w => value (I.logPoint w)) (fun w => value (J.logPoint w)) Φ := by
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  refine ⟨hI.2.2.2.1, hJ.2.2.2.1, sI.diff, sJ.diff, sI.inj, sJ.inj, hc, fun w hw => (hv w hw).1,
    fun w hw => by show value (I.logPoint (Φ w)) = value (J.logPoint w); rw [(hv w hw).2], ?_, ?_⟩
  · intro w hw h
    have hr := sI.mem w hw
    have hne : I.logPoint w ≠ pole := sI.fin w ⟨hw.1.le, hw.2⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz0 : z = 0 := by
      have : value (I.logPoint w) = z := by rw [← hz]; rfl
      exact this.symm.trans h
    obtain ⟨S, hS, h0S⟩ := stub_facts I hI
    have h0 : pt 0 ∈ I.stub.trace := hS ▸ mem_image_of_mem _ h0S
    apply hr.2
    intro h'
    have : pt 0 = I.logPoint w := by rw [← hz, hz0]; rfl
    rw [← this] at h'
    exact connectedComponentIn_subset _ _ h' h0
  · obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts J hJ
    obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts J hJ
    have hsub : pt ⁻¹' J.fill ⊆ localCoord J.outer.diskChart '' ball 0 1 := hKs
    -- a circle near the boundary misses the hole
    have hcont : ContinuousOn (localCoord J.outer.diskChart) (ball 0 1) := hDd.continuousOn
    obtain ⟨r, hr0, hr1, hrK⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ ζ : ℂ, ‖ζ‖ = r → localCoord J.outer.diskChart ζ ∉ pt ⁻¹' J.fill := by
      have hU : ∀ r : Ioo (0 : ℝ) 1, IsOpen (localCoord J.outer.diskChart '' ball 0 r.1) := fun r =>
        hDo _ (ball_subset_ball r.2.2.le) isOpen_ball
      have hcov : pt ⁻¹' J.fill ⊆ ⋃ r : Ioo (0 : ℝ) 1, localCoord J.outer.diskChart '' ball 0 r.1 := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hsub hy
        rw [mem_ball_zero_iff] at hz
        have h0 := norm_nonneg z
        refine mem_iUnion.2 ⟨⟨(‖z‖ + 1) / 2, by linarith, by linarith⟩, z, ?_, rfl⟩
        rw [mem_ball_zero_iff]
        show ‖z‖ < (‖z‖ + 1) / 2
        linarith
      haveI : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      obtain ⟨r0, hr0⟩ := hKc.elim_directed_cover _ hU hcov (Monotone.directed_le fun a b h =>
        image_mono (ball_subset_ball (Subtype.coe_le_coe.2 h)))
      have h1 := r0.2.1
      have h2 := r0.2.2
      refine ⟨(r0.1 + 1) / 2, by linarith, by linarith, fun ζ hζ h => ?_⟩
      obtain ⟨z, hz, e⟩ := hr0 h
      rw [mem_ball_zero_iff] at hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      have hζ1 : ζ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hζ]; linarith
      rw [hDi hz1 hζ1 e, hζ] at hz
      linarith
    have hnl := no_log_loop hDd hDi hD0 hr0 hr1 (S := (fun w => value (J.logPoint w)) '' strip J.modulus) (by
      intro θ
      have hz : (r : ℂ) * exp (θ * Complex.I) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
        exact hr1
      have hzr : ‖(r : ℂ) * exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
      have hreg : pt (localCoord J.outer.diskChart (r * exp (θ * Complex.I))) ∈ J.region := by
        rw [← hKimg]
        exact mem_image_of_mem _ ⟨mem_image_of_mem _ hz, hrK _ hzr⟩
      obtain ⟨w, hw, e⟩ := sJ.surj _ hreg
      exact ⟨w, hw, by show value (J.logPoint w) = _; rw [e]; rfl⟩)
    exact hnl

theorem trace_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).trace = g '' c.trace := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
  refine Eq.trans ?_ (congrArg (g '' ·) (IGBlueprint.Lib.N15_3G1Cut.trace_eq_range c).symm)
  exact range_comp g c.rep

theorem finish_map' (c : Curve) (g : Sph → Sph) (hg : ContinuousOn g c.trace) : (c.map g).finish = g c.finish := by
  rw [IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace c) subset_rfl hg, IGBlueprint.Lib.N4_3Rep.finish_ofRaw,
    IGBlueprint.Lib.N17_2Chart.comp_apply]
  exact congrArg g (IGBlueprint.Lib.N17_2Chart.run_coe c 1).symm

theorem contOn_atInf {f : ℂ → ℂ} (hf : Continuous f) {S : Set Sph} (hS : ∀ p ∈ S, ∃ z, p = pt z) :
    ContinuousOn (atInfinity f) S := by
  intro p hp
  obtain ⟨z, rfl⟩ := hS p hp
  have : ContinuousAt (atInfinity f) (pt z) :=
    OnePoint.continuousAt_coe.2 (by exact (OnePoint.continuous_coe.comp hf).continuousAt)
  exact this.continuousWithinAt

/-- The segment of the inner edge of a marked cut, as a curve. -/
theorem edge_line (a b : ℝ) :
    (((linePiece a b).map (atInfinity (fun z => z * Complex.I))).trace
        ⊆ pt '' ((fun s : ℝ => (s : ℂ) * Complex.I) '' uIcc a b)) ∧
      ((linePiece a b).map (atInfinity (fun z => z * Complex.I))).finish = pt (b * Complex.I) := by
  have hS : ∀ p ∈ (linePiece a b).trace, ∃ z, p = pt z := by
    intro p hp
    rw [IGBlueprint.Lib.N7_4.linePiece_trace] at hp
    obtain ⟨t, -, rfl⟩ := hp
    exact ⟨_, rfl⟩
  have hc := contOn_atInf (f := fun z => z * Complex.I) (continuous_id.mul continuous_const) hS
  refine ⟨?_, ?_⟩
  · rw [trace_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_trace]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨_, ⟨a + t * (b - a), ?_, rfl⟩, rfl⟩
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨t, ht, rfl⟩
  · rw [finish_map' _ _ hc, IGBlueprint.Lib.N7_4.linePiece_finish]
    rfl

/-- The arc of the line in the strip, and the data common to the two readings. -/
theorem line_facts (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioo (0 : ℝ) 1) (hs : J.stub = stubAfter I (A.part 0 T)) :
    ContinuousOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      InjOn (fun u => value ((A.part 0 T).run u)) (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 T).run u = pt (value ((A.part 0 T).run u))) ∧
      value ((A.part 0 T).run 0) = I.driver * Complex.I ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (value ((A.part 0 T).run u)).re ∈ Ico 0 I.modulus) ∧
      value ((A.part 0 T).run 1) = value (A.part 0 T).finish ∧
      (A.part 0 T).start = pt (I.driver * Complex.I) ∧
      J.stub.trace = I.stub.trace ∪ (fun u => I.logPoint (value ((A.part 0 T).run u))) '' Icc 0 1 ∧
      ContinuousOn (I.logPoint ∘ value) (A.part 0 T).trace ∧
      I.stub.finish = ((A.part 0 T).map (I.logPoint ∘ value)).start := by
  set B := A.part 0 T with hB
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hBs : B.Simple := IGBlueprint.Lib.N4_5B.simple_part hA.1 le_rfl hT.1 hT.2.le
  have hBstart : B.start = pt (I.driver * Complex.I) := by
    rw [hB, IGBlueprint.Lib.N31_6.start_part]
    exact hA.2.1.trans (by rfl)
  have hBt : B.trace = A.run '' Icc 0 T := IGBlueprint.Lib.N15_1.trace_part A le_rfl hT.1.le hT.2.le
  have hstr : ∀ p ∈ B.trace, ∃ z : ℂ, p = pt z ∧ z.re ∈ Ico 0 I.modulus := by
    intro p hp
    rw [hBt] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    have : A.run u ∈ A.trace := ⟨u, ⟨hu.1, hu.2.trans hT.2.le⟩, rfl⟩
    rcases hA.2.2.2 this with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
    · exact ⟨z, e.symm, hz.1.le, hz.2⟩
    · exact ⟨z, e.symm, by rw [hz]; exact ⟨le_rfl, hm⟩⟩
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, ∃ z : ℂ, B.run u = pt z ∧ z.re ∈ Ico 0 I.modulus := fun u hu =>
    hstr _ ⟨u, hu, rfl⟩
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = pt (value (B.run u)) := by
    intro u hu
    obtain ⟨z, e, -⟩ := hrun u hu
    rw [e]; rfl
  have hfin1 : value (B.run 1) = value B.finish := rfl
  have sI := strip_facts I hI
  have hK : IsCompact B.trace := (IGBlueprint.Lib.N27_3Fin.isCompact_trace B)
  have hfc : ContinuousOn (I.logPoint ∘ value) B.trace := by
    refine sI.cont.comp (fun p hp => ?_) (fun p hp => ?_)
    · obtain ⟨z, rfl, -⟩ := hstr p hp
      exact (OnePoint.continuousAt_coe.2 (by exact continuousAt_id)).continuousWithinAt
    · obtain ⟨z, rfl, hz⟩ := hstr p hp
      exact Ico_subset_Icc_self hz
  have hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start := by
    rw [IGBlueprint.Lib.N27_4.start_map_eq hK subset_rfl hfc, hBstart]
    exact hI.2.2.2.2.2.1.symm
  refine ⟨?_, ?_, hpt, ?_, ?_, hfin1, hBstart, ?_, hfc, hjoin⟩
  · have h1 : ContinuousOn (fun u => B.run u) (Icc 0 1) := (IGBlueprint.Lib.N17_2Window.continuous_run B).continuousOn
    intro u hu
    have h2 : ContinuousAt value (B.run u) := by
      rw [hpt u hu]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt (h1 u hu)
  · intro a ha b hb e
    refine hBs ha hb ?_
    rw [hpt a ha, hpt b hb]
    exact congrArg pt e
  · show value B.start = _
    rw [hBstart]; rfl
  · intro u hu
    obtain ⟨z, e, hz⟩ := hrun u hu
    rw [e]; exact hz
  · rw [hs, stubAfter, IGBlueprint.Lib.N42_1JoinGeometry.trace_join hjoin, trace_map' B _ hfc]
    congr 1
    rw [Curve.trace, image_image]
    rfl

/-- PIECE 2. The tip of the new stub is read at one height of the inner edge of the new strip only. -/
theorem tip_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (y y' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hy : Tendsto Φ (𝓝[J.openStrip] (y * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hy' : Tendsto Φ (𝓝[J.openStrip] (y' * Complex.I)) (𝓝 (value (A.part 0 T).finish))) : y = y' := by
  have h := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  have sJ := strip_facts J hJ
  obtain ⟨αc, αi, hpt, h0, hre, h1, -, htr, -, -⟩ := line_facts I J A T hI hA hT hs
  set α : ℝ → ℂ := fun u => value ((A.part 0 T).run u) with hα
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have contP : ∀ y : ℝ, Tendsto (fun w => value (J.logPoint w)) (𝓝[strip J.modulus] (y * Complex.I))
      (𝓝 (value (J.logPoint (y * Complex.I)))) := by
    intro y
    have hre0 : ((y : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ContinuousAt value (J.logPoint (y * Complex.I)) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin _ ⟨hre0.ge, by rw [hre0]; exact h.posJ⟩)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    have h3 := sJ.cont (y * Complex.I) ⟨hre0.ge, by rw [hre0]; exact h.posJ.le⟩
    exact h2.tendsto.comp (h3.mono fun a ha => Ioo_subset_Icc_self ha)
  refine h.height_unique contQ contP (T := (fun p => value p) '' J.stub.trace) (fun y => ?_) (fun w hw h' => ?_)
    αc αi (by rw [hα]; show (value ((A.part 0 T).run 0)).re = 0; rw [h0]; simp) hre (fun z hz h' => ?_)
    (fun u hu n h' => ?_) (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy)
    (by rw [hα]; show Tendsto Φ _ (𝓝 (value ((A.part 0 T).run 1))); rw [h1]; exact hy')
  · exact mem_image_of_mem _ (sJ.edge _ (by simp))
  · obtain ⟨p, hp, e⟩ := h'
    have hr := sJ.mem w hw
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    rw [hS] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (sJ.fin w ⟨hw.1.le, hw.2⟩)
    have hxz : z = x := by
      have e' : z = value (J.logPoint w) := e
      rw [e', ← hx]; rfl
    refine hr.2 fun h'' => ?_
    have : J.logPoint w ∈ J.stub.trace := by
      rw [← hx, hS]
      exact ⟨z, hz, by rw [hxz]; rfl⟩
    exact connectedComponentIn_subset _ _ h'' this
  · obtain ⟨p, hp, e⟩ := h'
    have hfin := sI.fin z ⟨hz.1.le, hz.2⟩
    have hr := sI.mem z hz
    obtain ⟨S, hS, -⟩ := stub_facts J hJ
    have hzJ : I.logPoint z ∈ J.stub.trace := by
      rw [hS] at hp ⊢
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨x', hx'⟩ := OnePoint.ne_infty_iff_exists.1 hfin
      have : x = x' := by
        have e' : x = value (I.logPoint z) := e
        rw [e', ← hx']; rfl
      exact ⟨x, hx, by rw [this]; exact hx'⟩
    have hznI : I.logPoint z ∉ I.stub.trace := fun h'' =>
      hr.2 fun h3 => connectedComponentIn_subset _ _ h3 h''
    rw [htr] at hzJ
    rcases hzJ with h'' | ⟨u, hu, e2⟩
    · exact absurd h'' hznI
    have e3 : I.logPoint (α u) = I.logPoint z := e2
    rcases (hre u hu).1.lt_or_eq with hpos | hzero
    · obtain ⟨n, hn⟩ := (sI.inj (α u) ⟨hpos, (hre u hu).2⟩ z hz).1 (congrArg value e3)
      exact ⟨u, hu, n, hn⟩
    · exact absurd (e3 ▸ sI.edge _ hzero.symm) hznI
  · obtain ⟨w, hw, e⟩ := h'
    have hzw : J.logPoint w = I.logPoint (α u) := by
      rw [← (hv w hw).2, e, sI.per]
    have hr := sJ.mem w hw
    refine hr.2 fun h3 => connectedComponentIn_subset _ _ h3 ?_
    rw [hzw, htr]
    exact Or.inr ⟨u, hu, rfl⟩

/-- A representative of the stub joined with a line, and the parameters of the line in it. -/
theorem joined_moves (I : AnnularCut) (B : Curve) (hfc : ContinuousOn (I.logPoint ∘ value) B.trace)
    (hjoin : I.stub.finish = (B.map (I.logPoint ∘ value)).start) :
    ∃ j : RawCurve, Curve.ofRaw j = stubAfter I B ∧ ∀ u : unitInterval, ∃ σ : unitInterval,
      j σ = I.logPoint (value (B.run u)) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (value (B.run t))) '' Icc (0 : ℝ) u := by
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  set g : Sph → Sph := I.logPoint ∘ value with hg
  set b : Curve := B.map g with hb
  have hab : I.stub.finish = b.start := hjoin
  set q := IGBlueprint.Lib.N17_2Chart.comp g B.rep hfc
    (fun u => IGBlueprint.Lib.N17_2Chart.rep_mem_trace B u) with hq
  have hbq : b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hfc
  have hmc : matchCost q b.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep b).symm)
  set j := IGBlueprint.Lib.WindSwap.pj hab with hj
  have hgα : ∀ u : unitInterval, q u = I.logPoint (α u) := by
    intro u
    show I.logPoint (value (B.rep u)) = I.logPoint (value (B.run u))
    rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hqr : ∀ u : unitInterval, q '' Iic u = (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, ⟨v.2.1, hv⟩, (hgα v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht.1, ht.2.trans u.2.2⟩, ht.2, hgα _⟩
  have hmove : ∀ u : unitInterval, ∃ σ : unitInterval, j σ = I.logPoint (α u) ∧
      j '' Iic σ = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) u := by
    intro u
    obtain ⟨s, e1, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc u
    have hb1 : ∀ w : unitInterval, b.run w = b.rep w := fun w => IGBlueprint.Lib.N17_2Chart.run_coe b w
    have s0 := s.2.1
    have s1 := s.2.2
    let σ : unitInterval := ⟨(1 + (s : ℝ)) / 2, by linarith, by linarith⟩
    have hup : ∀ w : unitInterval, ∀ v : unitInterval, (v : ℝ) = (1 + (w : ℝ)) / 2 → j v = b.rep w := by
      intro w v hv
      show IGBlueprint.Lib.WindSwap.gj I.stub b v = _
      unfold IGBlueprint.Lib.WindSwap.gj
      rcases w.2.1.lt_or_eq with h0 | h0
      · rw [if_neg (by rw [hv]; linarith), show 2 * (v : ℝ) - 1 = w by rw [hv]; ring, hb1]
      · rw [if_pos (by rw [hv, ← h0]; norm_num), show 2 * (v : ℝ) = 1 by rw [hv, ← h0]; norm_num]
        have h5 : I.stub.run 1 = b.run 0 := hab
        have h6 : b.run 0 = b.rep w := by
          have : w = 0 := Subtype.ext h0.symm
          rw [this]
          exact hb1 0
        exact h5.trans h6
    refine ⟨σ, ?_, ?_⟩
    · rw [hup s σ rfl, ← e1, hgα]
    · rw [← hqr, e2]
      apply Subset.antisymm
      · rintro _ ⟨v, hv, rfl⟩
        have hv' : (v : ℝ) ≤ (1 + (s : ℝ)) / 2 := hv
        by_cases h2 : (v : ℝ) ≤ 1 / 2
        · refine Or.inl ⟨2 * v, ⟨by linarith [v.2.1], by linarith⟩, ?_⟩
          show _ = IGBlueprint.Lib.WindSwap.gj I.stub b v
          unfold IGBlueprint.Lib.WindSwap.gj
          rw [if_pos h2]
        · push Not at h2
          have hw : 2 * (v : ℝ) - 1 ∈ unitInterval := ⟨by linarith, by linarith [v.2.2]⟩
          refine Or.inr ⟨⟨_, hw⟩, ?_, (hup ⟨_, hw⟩ v (by push_cast; ring)).symm⟩
          show 2 * (v : ℝ) - 1 ≤ s
          linarith
      · rintro p (⟨t, ht, rfl⟩ | ⟨w, hw, rfl⟩)
        · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
          · show t / 2 ≤ (1 + (s : ℝ)) / 2
            linarith [ht.2]
          · show IGBlueprint.Lib.WindSwap.gj I.stub b (t / 2) = _
            unfold IGBlueprint.Lib.WindSwap.gj
            rw [if_pos (by linarith [ht.2]), show 2 * (t / 2) = t by ring]
        · have hw' : (w : ℝ) ≤ s := hw
          have w0 := w.2.1
          have w1 := w.2.2
          refine ⟨⟨(1 + (w : ℝ)) / 2, by linarith, by linarith⟩, ?_, hup w _ rfl⟩
          show (1 + (w : ℝ)) / 2 ≤ (1 + (s : ℝ)) / 2
          linarith
  refine ⟨j, ?_, hmove⟩
  exact (IGBlueprint.Lib.WindSwap.join_eq hab).symm

/-- PIECE 3. The arm conditions hold for one force mark only. -/
theorem force_one (I J : AnnularCut) (A : Curve) (T : ℝ) (Φ : ℂ → ℂ) (F F' : ℝ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioo (0 : ℝ) 1) (hJ : J.marked) (ho : J.outer = I.outer)
    (hs : J.stub = stubAfter I (A.part 0 T)) (hc : ContinuousOn Φ J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hd : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 (value (A.part 0 T).finish)))
    (hF : F ∈ Icc J.driver (J.driver + fullTurn)) (hF' : F' ∈ Icc J.driver (J.driver + fullTurn))
    (h : Arms I J (A.part 0 T) Φ F) (h' : Arms I J (A.part 0 T) Φ F') : F = F' := by
  have hR := read_facts I J Φ hI hJ ho hc hv
  have sI := strip_facts I hI
  obtain ⟨αc, αi, hpt, h0, hre, h1, hBstart, htr, hfc, hjoin⟩ := line_facts I J A T hI hA hT hs
  set B := A.part 0 T with hB
  set α : ℝ → ℂ := fun u => value (B.run u) with hα
  have hdf : I.driver ≤ I.force := by
    have := hI.2.2.2.2.2.2.1.1
    linarith
  have hfd : I.force ≤ I.driver + fullTurn := by
    have := hI.2.2.2.2.2.2.1.2
    linarith
  have hBS : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    rintro p ⟨u, hu, rfl⟩
    exact ⟨_, hpt u hu⟩
  have hval : ∀ z : ℂ, pt z ∈ B.trace → ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    rintro z ⟨u, hu, e⟩
    refine ⟨u, hu, ?_⟩
    show z = value (B.run u)
    rw [e]; rfl
  -- the two arms
  have arm1 : ∀ z : ℂ, pt z ∈ (I.pieces B true).1.trace →
      (∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force I.driver
    have hj : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
      rw [hfl, hBstart]
    have e : (I.pieces B true).1.trace
        = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).trace ∪ B.trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_ge hdf] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · exact Or.inr (hval z hz)
  have arm2 : ∀ z : ℂ, pt z ∈ (I.pieces B true).2.trace →
      (∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ := by
    intro z hz
    obtain ⟨htl, hfl⟩ := edge_line I.force (I.driver + fullTurn)
    have hdc : ContinuousOn (atInfinity (deck 1)) B.trace :=
      contOn_atInf (f := deck 1) (continuous_id.add continuous_const) hBS
    have hdk : ∀ w : ℂ, deck 1 w = w + τ := by
      intro w
      simp [deck, fullTurn, τ]
    have hj : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
        = (AnnularCut.liftShift B 1).start := by
      rw [hfl]
      show _ = (B.map (atInfinity (deck 1))).start
      rw [IGBlueprint.Lib.N27_4.start_map_eq (IGBlueprint.Lib.N27_3Fin.isCompact_trace B) subset_rfl hdc, hBstart]
      show _ = pt (deck 1 (I.driver * Complex.I))
      rw [hdk]
      congr 1
      simp [fullTurn, τ]
      ring
    have e : (I.pieces B true).2.trace
        = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).trace
          ∪ (AnnularCut.liftShift B 1).trace :=
      IGBlueprint.Lib.N42_1JoinGeometry.trace_join hj
    rw [e] at hz
    rcases hz with hz | hz
    · obtain ⟨_, ⟨s, hs', rfl⟩, e'⟩ := htl hz
      rw [uIcc_of_le hfd] at hs'
      exact Or.inl ⟨s, hs', (OnePoint.coe_injective e').symm⟩
    · have e2 : (AnnularCut.liftShift B 1).trace = atInfinity (deck 1) '' B.trace := trace_map' B _ hdc
      rw [e2] at hz
      obtain ⟨p, hp, e'⟩ := hz
      obtain ⟨w, rfl⟩ := hBS p hp
      obtain ⟨u, hu, e3⟩ := hval w hp
      have : deck 1 w = z := OnePoint.coe_injective e'
      exact Or.inr ⟨u, hu, by rw [← this, hdk, e3]⟩
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  -- two different force marks give a retraced interval
  have key : ∀ F F' : ℝ, F < F' → J.driver ≤ F → F' ≤ J.driver + fullTurn → Arms I J B Φ F → Arms I J B Φ F' →
      False := by
    intro F F' hlt hF hF' h h'
    have hne : ∀ y : ℝ, (𝓝[J.openStrip] ((y : ℂ) * Complex.I)).NeBot := by
      intro y
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have e : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hR.posJ.ne]
      exact ⟨by simp, by simpa using hR.posJ.le⟩
    have both : ∀ y ∈ Icc F F', ∃ z, Tendsto Φ (𝓝[strip J.modulus] (y * Complex.I)) (𝓝 z) ∧
        ((∃ s ∈ Icc I.driver I.force, z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u) ∧
        ((∃ s ∈ Icc I.force (I.driver + 2 * π), z = s * Complex.I) ∨ ∃ u ∈ Icc (0 : ℝ) 1, z = α u + τ) := by
      intro y hy
      obtain ⟨z1, m1, t1⟩ := h'.1 y ⟨hF.trans hy.1, hy.2⟩
      obtain ⟨z2, m2, t2⟩ := h.2 y ⟨hy.1, hy.2.trans hF'⟩
      haveI := hne y
      have e : z1 = z2 := tendsto_nhds_unique t1 t2
      exact ⟨z1, t1, arm1 z1 m1, arm2 z1 (e ▸ m2)⟩
    choose! φ hφ using both
    have φc : ContinuousOn φ (Icc F F') := hR.continuousOn_edge fun y hy => (hφ y hy).1
    obtain ⟨u1, u2, hu, hsub, hr⟩ := retrace_interval αc αi (d := I.driver) (f := I.force) hlt φc
      (fun c c' hcc hsub b hb => hR.edge_not_const hcc (fun y hy => (hφ y (hsub hy)).1) hb)
      (fun y hy => (hφ y hy).2.1) (fun y hy => (hφ y hy).2.2)
    -- the parameters of the line carried to the joined stub
    obtain ⟨j, hjs, hmove⟩ := joined_moves I B hfc hjoin
    obtain ⟨e, heg, he⟩ := hJ.2.2.2.2.2.2.2.1
    have hjr : Curve.ofRaw j = e.prefixTo J.time := by rw [hjs, ← he.1, hs]
    have hu1 : u1 ∈ Icc (0 : ℝ) 1 := hsub ⟨le_rfl, hu.le⟩
    have hconst : ∀ u ∈ Icc u1 u2, I.logPoint (α u) = I.logPoint (α u1) := by
      intro u huu
      have huI := hsub huu
      obtain ⟨σ1, v1, i1⟩ := hmove ⟨u1, hu1⟩
      obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
      have heq : j '' Iic σ = j '' Iic σ1 := by
        rw [i, i1]
        apply Subset.antisymm
        · refine union_subset subset_union_left ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t u1 with h3 | h3
          · exact Or.inr ⟨t, ⟨ht.1, h3⟩, rfl⟩
          · have ht2 : t ∈ Icc u1 u2 := ⟨h3.le, le_trans ht.2 huu.2⟩
            rcases hr t ht2 with h4 | ⟨v, hv, n, h4⟩
            · exact Or.inl (sI.edge _ h4)
            · refine Or.inr ⟨v, hv, ?_⟩
              show I.logPoint (α v) = I.logPoint (α t)
              rw [h4, sI.per]
        · exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl huu.1))
      have := IGBlueprint.Lib.N79_1RingEdge.no_retrace heg hjr heq
      rw [v1, v] at this
      exact this.symm
    refine hR.q_not_const_arc contQ hu (αc.mono hsub) (αi.mono hsub) (fun u huu => hre u (hsub huu))
      (b := value (I.logPoint (α u1))) fun u huu => ?_
    show value (I.logPoint (α u)) = value (I.logPoint (α u1))
    rw [hconst u huu]
  rcases lt_trichotomy F F' with hlt | hlt | hlt
  · exact (key F F' hlt hF.1 hF'.2 h h').elim
  · exact hlt
  · exact (key F' F hlt hF'.1 hF.2 h' h).elim

/-- The ring map of a marked cut in the disk coordinates of its outer region. -/
theorem cut_ringMap (I : AnnularCut) (hI : I.marked) : ∃ F : ℂ → ℂ, IGBlueprint.Lib.RingGrowth.RingMap
    (Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill)) I.modulus F ∧
    Function.invFunOn (localCoord I.outer.diskChart) (ball 0 1) '' (pt ⁻¹' I.fill) ⊆ ball 0 1 := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  obtain ⟨hKc, hKs, hKn, hKimg⟩ := hole_facts I hI
  have sI := strip_facts I hI
  set m := I.modulus with hmdef
  set D := localCoord I.outer.diskChart with hD
  set E := Function.invFunOn D (ball 0 1) with hE
  set X := pt ⁻¹' I.fill with hX
  set R : Set ℂ := IGBlueprint.Lib.N30_1FinKoebe.Ann (Real.exp (-m)) 1 with hR
  have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
  have hDo' : IsOpen (D '' ball 0 1) := hDo _ subset_rfl isOpen_ball
  have hEd : DifferentiableOn ℂ E (D '' ball 0 1) := IGBlueprint.Lib.RingGrowth.differentiableOn_inv isOpen_ball hDd hDb
  have hEm : MapsTo E (D '' ball 0 1) (ball 0 1) := hDb.surjOn.mapsTo_invFunOn
  have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
  have hEi : InjOn E (D '' ball 0 1) := fun x hx y hy e => by rw [← hDE x hx, ← hDE y hy, e]
  have hEimg : E '' (D '' ball 0 1) = ball 0 1 := by
    apply Subset.antisymm (image_subset_iff.2 hEm)
    intro z hz
    exact ⟨D z, mem_image_of_mem _ hz, hDb.injOn.leftInvOn_invFunOn hz⟩
  have hKball : E '' X ⊆ ball 0 1 := image_subset_iff.2 fun x hx => hEm (hKs hx)
  set g : ℂ → Sph := fun z => I.map (pt z) with hg
  set G : ℂ → ℂ := fun z => value (g z) with hG
  have hrm : ∀ z ∈ R, pt z ∈ pt '' AnnularCut.ring m := fun z hz => ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, g z ≠ pole := fun z hz h =>
    pole_notin_outer I hI (h ▸ (hext.1.2.2.1.mapsTo (hrm z hz)).1)
  have hgG : ∀ z ∈ R, g z = pt (G z) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hnp z hz)
    show g z = pt (value (g z))
    rw [← hw]
    rfl
  have hgim : g '' R = pt '' (D '' ball 0 1 \ X) := by
    rw [hKimg, ← hext.1.2.2.1.image_eq, image_image]
    rfl
  have hGim : G '' R = D '' ball 0 1 \ X := by
    apply OnePoint.coe_injective.image_injective
    change _ = pt '' (D '' ball 0 1 \ X)
    rw [← hgim]
    change pt '' (G '' R) = g '' R
    rw [image_image]
    exact image_congr fun z hz => (hgG z hz).symm
  have hGi : InjOn G R := by
    intro a ha b hb e
    have h1 : g a = g b := by rw [hgG a ha, hgG b hb, e]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn (hrm a ha) (hrm b hb) h1)
  have hGd : DifferentiableOn ℂ G R := fun z hz =>
    (hext.1.2.2.2.2 z (hrm z hz) (hnp z hz)).differentiableWithinAt
  have hGm : MapsTo G R (D '' ball 0 1) := fun z hz => (hGim ▸ mem_image_of_mem G hz : G z ∈ D '' ball 0 1 \ X).1
  have hFimg : (E ∘ G) '' R = ball 0 1 \ (E '' X) := by
    rw [image_comp, hGim, hEi.image_sdiff_subset hKs, hEimg]
  have hb : BijOn (E ∘ G) R (ball 0 1 \ (E '' X)) := by
    rw [← hFimg]
    exact InjOn.bijOn_image fun a ha b hb e => hGi ha hb (hEi (hGm ha) (hGm hb) e)
  have hXc : IsCompact (E '' X) := hKc.image_of_continuousOn (hEd.continuousOn.mono hKs)
  refine ⟨E ∘ G, ringMap_of hm hXc hKball (hEd.comp hGd hGm) hb fun z hz => ?_, hKball⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ Real.exp_pos _)
  have hw0 : (log z + m).re = 0 := by
    rw [add_re, log_re, ofReal_re, hz, Real.log_exp]
    ring
  have hfill : g z ∈ I.stub.trace := by
    have := sI.edge _ hw0
    show I.map (pt z) ∈ I.stub.trace
    rwa [AnnularCut.logPoint, ← hmdef, add_sub_cancel_right, exp_log hz0] at this
  have hsub : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hzc : z ∈ closure R := by
    have hw : log z + m ∈ closure (strip m) := by
      have e : strip m = re ⁻¹' Ioo 0 m := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      show (log z + m).re ∈ Icc 0 m
      rw [hw0]
      exact ⟨le_rfl, hm.le⟩
    have hc : Continuous fun w : ℂ => exp (w - m) := continuous_exp.comp (continuous_id.sub continuous_const)
    have h1 := image_closure_subset_closure_image hc (mem_image_of_mem (fun w : ℂ => exp (w - m)) hw)
    rw [add_sub_cancel_right, exp_log hz0] at h1
    refine closure_mono (image_subset_iff.2 fun w hw => ?_) h1
    refine ⟨?_, ?_⟩
    · rw [norm_exp]; apply Real.exp_lt_exp.2; simp; linarith [hw.1]
    · rw [norm_exp]; apply Real.exp_lt_one_iff.2; simp; linarith [hw.2]
  have hgc : ContinuousOn g (closure R) := by
    refine hext.2.comp OnePoint.continuous_coe.continuousOn fun z hz => ?_
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (show g z ≠ pole from fun h =>
    pole_notin_outer I hI (hI.2.1 (h ▸ hsub hfill)))
  have hxX : x ∈ X := by
    show pt x ∈ I.fill
    rw [show pt x = g z from hx]
    exact hsub hfill
  have h1 : Tendsto g (𝓝[R] z) (𝓝 (pt x)) := by
    rw [show pt x = g z from hx]
    exact (hgc z hzc).mono subset_closure
  have h2 : Tendsto G (𝓝[R] z) (𝓝 x) := by
    have h3 : ContinuousAt value (pt x) := OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h3.tendsto.comp h1
  refine ⟨E x, mem_image_of_mem _ hxX, ?_⟩
  exact ((hEd.continuousOn.continuousAt (hDo'.mem_nhds (hKs hxX))).tendsto).comp h2

/-- PIECE 1. A longer piece of the line makes the modulus strictly smaller (strict growth of the hull of a generated ray,
strict monotonicity of the modulus of a ring). -/
theorem modulus_falls (I J J' : AnnularCut) (A : Curve) (T T' : ℝ) (hI : I.marked) (hA : LineData I A)
    (hD : Driven I A) (h0 : 0 < T) (hTT : T < T') (h1 : T' < 1) (hJ : J.marked) (hJ' : J'.marked)
    (ho : J.outer = I.outer) (ho' : J'.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T))
    (hs' : J'.stub = stubAfter I (A.part 0 T')) : J'.modulus < J.modulus := by
  have hT : T ∈ Ioo (0 : ℝ) 1 := ⟨h0, hTT.trans h1⟩
  have hT' : T' ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans hTT, h1⟩
  have hR := read_facts I I id hI hI rfl continuousOn_id (fun w hw => ⟨hw, rfl⟩)
  have sI := strip_facts I hI
  obtain ⟨-, -, -, -, -, -, -, htr, -, -⟩ := line_facts I J A T hI hA hT hs
  obtain ⟨αc, αi, -, -, hre, -, -, htr', hfc, hjoin⟩ := line_facts I J' A T' hI hA hT' hs'
  set B := A.part 0 T with hB
  set B' := A.part 0 T' with hB'
  set α : ℝ → ℂ := fun u => value (B'.run u) with hα
  -- the parameter of the shorter line in the longer one
  have hBt : ∀ t : ℝ, 0 < t → t < 1 → (A.part 0 t).trace = A.run '' Icc 0 t := fun t ht ht1 =>
    IGBlueprint.Lib.N15_1.trace_part A le_rfl ht.le ht1.le
  set q := IGBlueprint.Lib.N4_5B.partP A 0 T' with hq
  have hbq : B' = Curve.ofRaw q := IGBlueprint.Lib.N4_5B.part_eq A 0 T'
  have hmc : matchCost q B'.rep = 0 :=
    IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (hbq.symm.trans (IGBlueprint.Lib.CurveMeas.ofRaw_rep B').symm)
  have hT0 : 0 < T' := hT'.1
  have hu0 : T / T' ∈ unitInterval := ⟨(div_pos h0 hT0).le, (div_le_one hT0).2 hTT.le⟩
  obtain ⟨s, -, e2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hmc ⟨_, hu0⟩
  have hqv : ∀ v : unitInterval, q v = A.run (T' * v) := by
    intro v
    show A.run (0 + (T' - 0) * v) = _
    rw [zero_add, sub_zero]
  have hqi : q '' Iic ⟨_, hu0⟩ = A.run '' Icc 0 T := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv' : (v : ℝ) ≤ T / T' := hv
      rw [le_div_iff₀ hT0] at hv'
      exact ⟨T' * v, ⟨mul_nonneg hT0.le v.2.1, by linarith⟩, (hqv v).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have hv : t / T' ∈ unitInterval := ⟨div_nonneg ht.1 hT0.le, (div_le_one hT0).2 (ht.2.trans hTT.le)⟩
      refine ⟨⟨_, hv⟩, show t / T' ≤ T / T' from div_le_div_of_nonneg_right ht.2 hT0.le, ?_⟩
      rw [hqv]
      exact congrArg _ (mul_div_cancel₀ t hT0.ne')
  have hαs : α '' Icc (0 : ℝ) s = value '' (A.run '' Icc 0 T) := by
    rw [← hqi, e2, image_image]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ht.1, ht.2.trans s.2.2⟩, ht.2, ?_⟩
      show value (B'.rep _) = value (B'.run t)
      rw [← IGBlueprint.Lib.N17_2Chart.run_coe]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v, ⟨v.2.1, hv⟩, ?_⟩
      show value (B'.run v) = value (B'.rep v)
      rw [IGBlueprint.Lib.N17_2Chart.run_coe]
  have hBα : (fun u => value (B.run u)) '' Icc (0 : ℝ) 1 = α '' Icc (0 : ℝ) s := by
    rw [hαs, ← hBt T hT.1 hT.2, ← hB]
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨B.run t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
  have hJt : J.stub.trace = I.stub.trace ∪ (fun t => I.logPoint (α t)) '' Icc (0 : ℝ) s := by
    rw [htr, ← image_image I.logPoint (fun u => value (B.run u)), hBα, image_image]
  -- the stubs and the fills
  have hmono : ∀ S S' : Set Sph, S ⊆ S' → (connectedComponentIn Sᶜ pole)ᶜ ⊆ (connectedComponentIn S'ᶜ pole)ᶜ :=
    fun S S' h => compl_subset_compl.2 (connectedComponentIn_mono _ (compl_subset_compl.2 h))
  have hsubT : J.stub.trace ⊆ J'.stub.trace := by
    rw [hJt, htr']
    exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl s.2.2))
  have hfsub : J.fill ⊆ J'.fill := hmono _ _ hsubT
  -- the ring maps
  obtain ⟨F, hF, -⟩ := cut_ringMap J hJ
  obtain ⟨F', hF', hsub'⟩ := cut_ringMap J' hJ'
  rw [ho] at hF
  rw [ho'] at hF' hsub'
  refine smaller_modulus hF hF' (image_mono (preimage_mono hfsub)) (fun hK => ?_) hsub'
  have hfsub' : J'.fill ⊆ J.fill := by
    obtain ⟨-, hDi, -, -, himg, hDo⟩ := chart_facts I hI
    set D := localCoord I.outer.diskChart with hD'
    set E := Function.invFunOn D (ball 0 1) with hE
    have hDb : BijOn D (ball 0 1) (D '' ball 0 1) := hDi.bijOn_image
    have hDE : ∀ x ∈ D '' ball 0 1, D (E x) = x := fun x hx => hDb.surjOn.rightInvOn_invFunOn hx
    have hXs : pt ⁻¹' J.fill ⊆ D '' ball 0 1 := by
      have := (hole_facts J hJ).2.1
      rwa [ho] at this
    have hXs' : pt ⁻¹' J'.fill ⊆ D '' ball 0 1 := by
      have := (hole_facts J' hJ').2.1
      rwa [ho'] at this
    intro p hp
    have hp' : p ∈ I.outer.region := ho' ▸ hJ'.2.1 hp
    rw [← himg] at hp'
    obtain ⟨x, -, rfl⟩ := hp'
    obtain ⟨y, hy, e⟩ := hK (mem_image_of_mem E (show x ∈ pt ⁻¹' J'.fill from hp))
    have : y = x := by
      rw [← hDE y (hXs hy), ← hDE x (hXs' hp), e]
    exact this ▸ hy
  have hfill : J.fill = J'.fill := Subset.antisymm hfsub hfsub'
  -- the line adds nothing: it is constant after the parameter
  obtain ⟨j, hjs, hmove⟩ := joined_moves I B' hfc hjoin
  obtain ⟨e, heg, he⟩ := hJ'.2.2.2.2.2.2.2.1
  have hjr : Curve.ofRaw j = e.prefixTo J'.time := by rw [hjs, ← he.1, hs']
  have hs1 : (s : ℝ) < 1 := by
    refine lt_of_le_of_ne s.2.2 fun h => ?_
    have h2 : α 1 ∈ α '' Icc (0 : ℝ) s := by rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [hαs] at h2
    obtain ⟨p, ⟨t, ht, rfl⟩, e'⟩ := h2
    have h3 : B'.run 1 = A.run T' := by
      have h4 : B'.finish = A.run T' := by
        rw [hbq, IGBlueprint.Lib.N4_3Rep.finish_ofRaw, hqv]
        simp
      exact h4
    have hstr : ∀ x ∈ Icc (0 : ℝ) 1, A.run x ∈ A.trace := fun x hx => ⟨x, hx, rfl⟩
    have hfin : ∀ x ∈ Icc (0 : ℝ) T', ∃ z, A.run x = pt z := by
      intro x hx
      have hm : A.run x ∈ B'.trace := by
        show A.run x ∈ (A.part 0 T').trace
        rw [hBt T' hT'.1 hT'.2]
        exact ⟨x, hx, rfl⟩
      obtain ⟨u, hu, e3⟩ := hm
      exact ⟨_, e3.symm.trans ((line_facts I J' A T' hI hA hT' hs').2.2.1 u hu)⟩
    obtain ⟨z1, hz1⟩ := hfin t ⟨ht.1, ht.2.trans hTT.le⟩
    obtain ⟨z2, hz2⟩ := hfin T' ⟨hT0.le, le_rfl⟩
    have h5 : A.run t = A.run T' := by
      have : z1 = z2 := by
        have e4 : value (A.run t) = value (B'.run 1) := e'
        rw [h3, hz1, hz2] at e4
        exact e4
      rw [hz1, hz2, this]
    have h6 : t = T' := hA.1 (show t ∈ unitInterval from ⟨ht.1, ht.2.trans hT.2.le⟩)
      (show T' ∈ unitInterval from ⟨hT0.le, hT'.2.le⟩) h5
    linarith [ht.2]
  have hconst : ∀ u ∈ Icc (s : ℝ) 1, I.logPoint (α u) = I.logPoint (α s) := by
    intro u hu
    have s0 := s.2.1
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨s0.trans hu.1, hu.2⟩
    obtain ⟨σ1, v1, i1⟩ := hmove s
    obtain ⟨σ, v, i⟩ := hmove ⟨u, huI⟩
    have hf1 : (connectedComponentIn (j '' Iic σ1)ᶜ pole)ᶜ = J.fill := by
      rw [i1]
      exact (congrArg (fun S : Set Sph => (connectedComponentIn Sᶜ pole)ᶜ) hJt).symm
    have hf2 : (connectedComponentIn (j '' Iic σ)ᶜ pole)ᶜ = J.fill := by
      refine Subset.antisymm ?_ ?_
      · rw [hfill]
        refine hmono _ _ ?_
        rw [i, htr']
        exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl hu.2))
      · rw [← hf1]
        refine hmono _ _ ?_
        rw [i1, i]
        exact union_subset_union subset_rfl (image_mono (Icc_subset_Icc le_rfl hu.1))
    have := (IGBlueprint.Lib.N79_1RingEdge.same_hull heg hjr
      (compl_injective (hf2.trans hf1.symm))).2
    rw [v1, v] at this
    exact this
  have contQ : ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
    intro w hw
    have h2 : ContinuousAt value (I.logPoint w) := by
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
      rw [← hz]
      exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
    exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)
  have hsub1 : Icc (s : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc s.2.1 le_rfl
  exact hR.q_not_const_arc contQ hs1 (αc.mono hsub1) (αi.mono hsub1) (fun u hu => hre u (hsub1 hu))
    (b := value (I.logPoint (α s))) fun u hu => congrArg value (hconst u hu)

/-- A generated ray's prefix fixes its time. -/
theorem time_det (e e' : PlaneRay) (s s' : ℝ) (hg : e.generated) (hg' : e'.generated)
    (heq : e.prefixTo s = e'.prefixTo s') : s = s' := by
  have htr : e.trace s = e'.trace s' := by
    rw [← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg s), ← IGBlueprint.Lib.N26_1.prefixTo_finiteTrace_eq (hg' s'), heq]
  exact IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (mem_insert 0 _) ((hg s).2.2.2 s le_rfl).2.1.1
    (htr ▸ ((hg' s').2.2.2 s' le_rfl).2.1.1)

/-- The reading of the new strip in the old one is fixed by its limit at the outer edge. -/
theorem phi_unique (I J : AnnularCut) (hI : I.marked) (hJm : 0 < J.modulus) (Φ Φ' : ℂ → ℂ)
    (hc : ContinuousOn Φ J.openStrip) (hc' : ContinuousOn Φ' J.openStrip)
    (hv : ∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w)
    (hv' : ∀ w ∈ J.openStrip, Φ' w ∈ I.openStrip ∧ I.logPoint (Φ' w) = J.logPoint w)
    (hm : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ)))
    (hm' : Tendsto Φ' (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))) : EqOn Φ Φ' J.openStrip := by
  have hS : IsPreconnected J.openStrip :=
    ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hJm.ne]
    exact ⟨hJm.le, le_rfl⟩
  have hring : ∀ z ∈ I.openStrip, pt (Complex.exp (z - I.modulus)) ∈ pt '' AnnularCut.ring I.modulus := by
    intro z hz
    have h0 : z.re ∈ Ioo 0 I.modulus := hz
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [Complex.norm_exp]
      apply Real.exp_lt_exp.2
      simp; linarith [h0.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff]
      simp; linarith [h0.2]
  have hg : ∀ w ∈ J.openStrip, ∃ n : ℤ, (Φ w - Φ' w).im / (2 * π) = n ∧ Φ w - Φ' w = n * (2 * π * Complex.I) := by
    intro w hw
    have h := (hv w hw).2.trans (hv' w hw).2.symm
    have h1 := hI.2.2.2.2.1.1.2.2.1.injOn (hring _ (hv w hw).1) (hring _ (hv' w hw).1) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h1)
    have e : Φ w - Φ' w = n * (2 * π * Complex.I) := by linear_combination hn
    refine ⟨n, ?_, e⟩
    rw [e]
    simp [Real.pi_ne_zero]
  have hgc : ContinuousOn (fun w => (Φ w - Φ' w).im / (2 * π)) J.openStrip :=
    (Complex.continuous_im.comp_continuousOn (hc.sub hc')).div_const _
  have key : ∀ a ∈ J.openStrip, ∀ b ∈ J.openStrip, ¬ (Φ a - Φ' a).im / (2 * π) < (Φ b - Φ' b).im / (2 * π) := by
    intro a ha b hb hlt
    obtain ⟨na, ea, -⟩ := hg a ha
    obtain ⟨nb, eb, -⟩ := hg b hb
    have hn : na < nb := by rw [ea, eb] at hlt; exact_mod_cast hlt
    have h1 : (na : ℝ) + 1 / 2 ∈ Icc ((Φ a - Φ' a).im / (2 * π)) ((Φ b - Φ' b).im / (2 * π)) := by
      rw [ea, eb]
      have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast hn
      constructor <;> linarith
    obtain ⟨c, hc1, e⟩ := hS.intermediate_value ha hb hgc h1
    obtain ⟨n, en, -⟩ := hg c hc1
    simp only at e
    rw [en] at e
    have : (2 : ℤ) * n = 2 * na + 1 := by
      have : (2 : ℝ) * n = 2 * na + 1 := by rw [e]; ring
      exact_mod_cast this
    omega
  intro w hw
  obtain ⟨n, en, hn⟩ := hg w hw
  have hlim : Tendsto (fun z => Φ z - Φ' z) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    simpa using hm.sub hm'
  have hev : (fun z => Φ z - Φ' z) =ᶠ[𝓝[J.openStrip] (J.modulus : ℂ)] fun _ => Φ w - Φ' w := by
    refine eventually_nhdsWithin_of_forall fun z hz => ?_
    obtain ⟨m, em, hzm⟩ := hg z hz
    have : m = n := by
      have : (Φ z - Φ' z).im / (2 * π) = (Φ w - Φ' w).im / (2 * π) :=
        le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))
      rw [em, en] at this
      exact_mod_cast this
    show Φ z - Φ' z = Φ w - Φ' w
    rw [hzm, hn, this]
  exact sub_eq_zero.1 (tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds).symm

/-- One side of `growth_det`: `A` is a prefix of `A'`. -/
theorem growth_det_prefix (I J J' : AnnularCut) (u : ℝ) (A A' : Curve) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hA' : LineData I A') (hD' : Driven I A') (hc : A.Prefix A')
    (hJ : I.growthCut A u J) (hJ' : I.growthCut A' u J') : J = J' := by
  obtain ⟨τ, hτ, he⟩ := hc
  obtain ⟨ho, hm, hmod, -, -, T, hT, hstub, hg⟩ := hJ
  obtain ⟨ho', hm', hmod', -, -, T', hT', hstub', hg'⟩ := hJ'
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => ?_
    have h1 : A.finish = A'.start := by
      rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h]
      rfl
    obtain ⟨w, hw, e⟩ := hA.2.2.1
    rw [h1, hA'.2.1] at e
    have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective e
    rw [this] at hw
    simp [AnnularCut.openStrip] at hw
  have hpp : A.part 0 T = A'.part 0 (τ * T) := by
    rw [← he]
    exact IGBlueprint.Lib.N1_1.part_part A' hτ ⟨hT.1.le, hT.2.le⟩
  rw [hpp] at hstub hg
  have hT1 : τ * T ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩
  have hTT : τ * T = T' := by
    rcases lt_trichotomy (τ * T) T' with h | h | h
    · have := modulus_falls I J J' A' _ _ hI hA' hD' hT1.1 h hT'.2 hm hm' ho ho' hstub hstub'
      rw [hmod, hmod'] at this
      exact absurd this (lt_irrefl u)
    · exact h
    · have := modulus_falls I J' J A' _ _ hI hA' hD' hT'.1 h hT1.2 hm' hm ho' ho hstub' hstub
      rw [hmod, hmod'] at this
      exact absurd this (lt_irrefl u)
  rw [hTT] at hstub hg
  have hstubs : J.stub = J'.stub := hstub.trans hstub'.symm
  have htime : J.time = J'.time := by
    obtain ⟨e, he1, he2⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', he1', he2'⟩ := hm'.2.2.2.2.2.2.2.1
    exact time_det e e' _ _ he1 he1' (he2.1.symm.trans (hstubs.trans he2'.1))
  have hf := hm.2.2.2.2.2.2.1
  have hf' := hm'.2.2.2.2.2.2.1
  have hJm : 0 < J.modulus := hm.2.2.2.1
  have houter : J.outer = J'.outer := ho.trans ho'.symm
  have hmods : J.modulus = J'.modulus := hmod.trans hmod'.symm
  obtain ⟨o, st, t, md, d, f⟩ := J
  obtain ⟨o', st', t', md', d', f'⟩ := J'
  dsimp only at houter hstubs htime hmods
  subst houter hstubs htime hmods
  obtain ⟨Φ, c1, v1, m1, d1, a1, b1⟩ := hg
  obtain ⟨Φ', c2, v2, m2, d2, a2, b2⟩ := hg'
  have hEq := phi_unique I ⟨o, st, t, md, d, f⟩ hI hJm Φ Φ' c1 c2 v1 v2 m1 m2
  have tr : ∀ (x : ℂ) (l : Filter ℂ), Tendsto Φ' (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l →
      Tendsto Φ (𝓝[AnnularCut.openStrip ⟨o, st, t, md, d, f⟩] x) l := fun x l h =>
    h.congr' (eventually_nhdsWithin_of_forall fun z hz => (hEq hz).symm)
  have hdd : d = d' := tip_one I ⟨o, st, t, md, d, f⟩ A' T' Φ d d' hI hA' hD' hT' hm ho hstub c1 v1 m1 d1
    (tr _ _ d2)
  subst hdd
  have hff : f = f' := by
    refine force_one I ⟨o, st, t, md, d, f⟩ A' T' Φ f f' hI hsep hA' hD' hT' hm ho hstub c1 v1 m1 d1
      ⟨by show d ≤ f; linarith [hf.1], by show f ≤ d + fullTurn; linarith [hf.2]⟩
      ⟨by show d ≤ f'; linarith [hf'.1], by show f' ≤ d + fullTurn; linarith [hf'.2]⟩ ⟨a1, b1⟩ ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := a2 y hy
      exact ⟨z, hz, tr _ _ h⟩
    · intro y hy
      obtain ⟨z, hz, h⟩ := b2 y hy
      exact ⟨z, hz, tr _ _ h⟩
  subst hff
  rfl

/-- **A growth cut is determined by the cut, the line and the level.** The lines are comparable by `lines_nested` (c1). -/
theorem growth_det (p : PairParameters) (I J J' : AnnularCut) (h : Fld I.window) (u : ℝ) (A A' : Curve) (hI : I.marked)
    (hsep : I.separated) (hA : I.lineBefore p h false A) (hA' : I.lineBefore p h false A')
    (hD : Driven I A) (hD' : Driven I A') (hc : A.Prefix A' ∨ A'.Prefix A)
    (hJ : I.growthCut A u J) (hJ' : I.growthCut A' u J') : J = J' := by
  have d : LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have d' : LineData I A' := ⟨hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1⟩
  rcases hc with hc | hc
  · exact growth_det_prefix I J J' u A A' hI hsep d d' hD' hc hJ hJ'
  · exact (growth_det_prefix I J' J u A' A hI hsep d' d hD hc hJ' hJ).symm

end IGBlueprint.QGrow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root79Transport
open IGBlueprint AnnularCut

open Metric in
open IGBlueprint.Lib.N30_1FinKoebe (Ann) in
open IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth IGBlueprint.Lib.N79_1RingEdge in
/-- A larger hole has a modulus which is not larger (the first half of `smaller_modulus`). -/
theorem le_modulus {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) : b ≤ a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have := Real.exp_le_exp.1 hle
  linarith

/-- Cuts with the same outer observation and stub have the same modulus. -/
theorem same_modulus {J J' : AnnularCut} (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = J'.outer)
    (hs : J.stub = J'.stub) : J.modulus = J'.modulus := by
  obtain ⟨F, hF, -⟩ := IGBlueprint.QGrow.cut_ringMap J hJ
  obtain ⟨F', hF', -⟩ := IGBlueprint.QGrow.cut_ringMap J' hJ'
  have hfill : J.fill = J'.fill := by unfold AnnularCut.fill; rw [hs]
  rw [← ho, ← hfill] at hF'
  exact le_antisymm (le_modulus hF' hF subset_rfl) (le_modulus hF hF' subset_rfl)

end IGBlueprint.Root79Transport
end
end
end

/-! ### ModulusAlong: part End -/
section

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

section
namespace IGBlueprint.Lib.GrownTip
open IGBlueprint
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.GrownRing (cAnn subset_closure_ann)
open IGBlueprint.Lib.RingGrowth (fill outer)

/-- `exists_tip` at a time up to the end of the line: the ray's own later points stand in for the line. -/
theorem exists_tip_end {m a T t' t'' : ℝ} {M : ℂ → Sph} {S O : Set Sph} {α : ℝ → ℂ} {g : ℂ → ℂ} {e : PlaneRay}
    (hm : 0 < m) (ha0 : 0 < a) (ha1 : a < 1)
    (hMc : ContinuousOn M (cAnn (Real.exp (-m)))) (hMi : InjOn M (Ann (Real.exp (-m)) 1))
    (hMd : DifferentiableOn ℂ (fun y => value (M y)) (Ann (Real.exp (-m)) 1))
    (hO : IsOpen O) (hpO : pole ∉ O) (hOc : IsPreconnected Oᶜ) (h0S : pt 0 ∈ S) (hSO : S ⊆ O)
    (hMS : ∀ y ∈ Ann (Real.exp (-m)) 1, M y ∉ S) (hMO : MapsTo M (Ann (Real.exp (-m)) 1) O)
    (hsurj : ∀ p ∈ O, p ∈ connectedComponentIn Sᶜ pole → p ∈ M '' Ann (Real.exp (-m)) 1)
    (hin : ∀ y : ℂ, ‖y‖ = Real.exp (-m) → M y ∈ S) (hout : ∀ y : ℂ, ‖y‖ = 1 → M y ∉ O)
    (hαc : ContinuousOn α (Icc 0 1)) (hαre : ∀ u ∈ Icc (0 : ℝ) 1, (α u).re ∈ Ico 0 m) (hαi : InjOn α (Icc 0 1))
    (hT : T ∈ Ioc (0 : ℝ) 1) (hre : 0 < (α T).re)
    (hend : pt (e.η t') = M (Complex.exp (α T - m)))
    (hHc : IsCompact (fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hHs : fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T) ⊆ ball 0 1)
    (hgc : ContinuousOn g (cAnn a)) (hgd : DifferentiableOn ℂ g (Ann a 1))
    (hgb : BijOn g (Ann a 1)
      (ball 0 1 \ fill (ball 0 1) (closedBall 0 (Real.exp (-m)) ∪ (fun u => Complex.exp (α u - m)) '' Icc 0 T)))
    (hge : BijOn g (sphere 0 1) (sphere 0 1)) (he : e.generated) (htt : t' < t'')
    (hZ : pt '' e.trace t' = S ∪ (fun u => M (Complex.exp (α u - m))) '' Icc 0 T) :
    ∃ z0 : ℂ, ‖z0‖ = a ∧ g z0 = Complex.exp (α T - m) ∧
      Tendsto (fun z => value (InverseOn (e.inv t') disc (M (g z)))) (𝓝[Ann a 1] z0) (𝓝 (cis (e.w t'))) := by
  set q := Real.exp (-m) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  set β : ℝ → ℂ := fun u => Complex.exp (α u - m) with hβ
  set L : ℝ → Sph := fun u => M (β u) with hL
  set K0T : Set ℂ := closedBall 0 q ∪ β '' Icc 0 T with hK0T
  set H : Set ℂ := fill (ball 0 1) K0T with hH
  set Z : Set Sph := pt '' e.trace t' with hZdef
  set U : Region := connectedComponentIn Zᶜ pole with hU
  have hTsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hnorm : ∀ u, ‖β u‖ = Real.exp ((α u).re - m) := by
    intro u
    rw [hβ]
    show ‖Complex.exp (α u - m)‖ = _
    rw [Complex.norm_exp]
    simp
  have hβc : ContinuousOn β (Icc 0 1) := Complex.continuous_exp.comp_continuousOn (hαc.sub continuousOn_const)
  have hβcl : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ cAnn q := by
    intro u hu
    refine ⟨?_, ?_⟩
    · rw [hnorm, hq]; exact Real.exp_le_exp.2 (by linarith [(hαre u hu).1])
    · rw [hnorm, Real.exp_le_one_iff]; linarith [(hαre u hu).2]
  have hβlt : ∀ u ∈ Icc (0 : ℝ) 1, β u ∈ ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff]
    linarith [(hαre u hu).2]
  have hβring : ∀ u ∈ Icc (0 : ℝ) 1, L u ∉ S → β u ∈ Ann q 1 := by
    intro u hu hS
    refine ⟨?_, mem_ball_zero_iff.1 (hβlt u hu)⟩
    rcases (hβcl u hu).1.lt_or_eq with h | h
    · exact h
    · exact absurd (hin _ h.symm) hS
  have hLO : ∀ u ∈ Icc (0 : ℝ) 1, L u ∈ O := by
    intro u hu
    by_cases hS : L u ∈ S
    · exact hSO hS
    · exact hMO (hβring u hu hS)
  have hLc : ContinuousOn L (Icc 0 1) := hMc.comp hβc hβcl
  have hZO : Z ⊆ O := by
    rw [hZ]
    rintro p (hp | ⟨u, hu, rfl⟩)
    · exact hSO hp
    · exact hLO u (hTsub hu)
  have hZc : IsClosed Z := by
    have h1 : (e.prefixTo t').trace = Z := Lib.N23_1.prefix_trace_eq he t'
    rw [← h1]
    exact (Lib.N19_2.isCompact_trace (e.prefixTo t')).isClosed
  have hSZ : S ⊆ Z := by rw [hZ]; exact subset_union_left
  have hLZ : ∀ u ∈ Icc (0 : ℝ) T, L u ∈ Z := fun u hu => by
    rw [hZ]; exact Or.inr ⟨u, hu, rfl⟩
  have hpZ : pole ∉ Z := fun h => hpO (hZO h)
  have hUZ : Disjoint U Z := disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ hp
  have hpU : pole ∈ U := mem_connectedComponentIn hpZ
  -- the hull
  have hK0H : K0T ∩ ball 0 1 ⊆ H := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann a 1) (Ann q 1) := by
    intro z hz
    have h1 := hgb.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hgcl : MapsTo g (cAnn a) (cAnn q) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hgc.mono (closure_ann_sub a)) (subset_closure_ann ha0 ha1 hz)
    exact closure_ann_sub q h1
  -- conditions of the corner lemma
  have hmc : ContinuousOn (fun z => M (g z)) (cAnn a) := hMc.comp hgc hgcl
  have hmi : InjOn (fun z => M (g z)) (Ann a 1) := hMi.comp hgb.injOn hgring
  have hmp : ∀ z ∈ Ann a 1, M (g z) ≠ pole := fun z hz h => hpO (h ▸ hMO (hgring hz))
  have hmd : DifferentiableOn ℂ (fun z => value (M (g z))) (Ann a 1) := hMd.comp hgd hgring
  have hin' : ∀ z : ℂ, ‖z‖ = a → M (g z) ∈ Z := by
    intro z hz
    obtain ⟨h1, h2⟩ := inner_to_hull ha0 ha1 hHc hgc hgd hgb hge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs h1, h3⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (comp_sub_fill hW h1 hwV)
    have h4 := (hgcl ⟨hz.ge, hz.le.trans ha1.le⟩).1
    rcases h3 with h | ⟨u, hu, h⟩
    · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) h4))
    · rw [← h]; exact hLZ u hu
  have hout' : ∀ z : ℂ, ‖z‖ = 1 → M (g z) ∈ Oᶜ := fun z hz =>
    hout _ (mem_sphere_zero_iff_norm.1 (hge.mapsTo (mem_sphere_zero_iff_norm.2 hz)))
  have hmU : MapsTo (fun z => M (g z)) (Ann a 1) U := by
    obtain ⟨z1, hz1⟩ : ∃ z1 : ℂ, ‖z1‖ = 1 := ⟨1, norm_one⟩
    set p := M (g z1) with hp
    have hpO' : p ∉ O := hout' z1 hz1
    have hpZ' : p ∉ Z := fun h => hpO' (hZO h)
    set W := connectedComponentIn Zᶜ p with hW
    have hWo : IsOpen W := hZc.isOpen_compl.connectedComponentIn
    have hz1c : z1 ∈ cAnn a := ⟨ha1.le.trans hz1.ge, hz1.le⟩
    have himg : IsPreconnected ((fun z => M (g z)) '' Ann a 1) :=
      (Lib.RingGrowth.isPreconnected_ann ha0.le).image _
        (hmc.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have himgZ : (fun z => M (g z)) '' Ann a 1 ⊆ Zᶜ := by
      rintro _ ⟨z, hz, rfl⟩ h
      rw [hZ] at h
      have hr := hgring hz
      rcases h with h | ⟨u, hu, h⟩
      · exact hMS _ hr h
      · have h' : L u = M (g z) := h
        have h1 : β u ∈ Ann q 1 := hβring u (hTsub hu) (by rw [h']; exact hMS _ hr)
        have h2 : β u = g z := hMi h1 hr h'
        exact (hgb.mapsTo hz).2 (h2 ▸ hK0H ⟨Or.inr ⟨u, hu, rfl⟩, hβlt u (hTsub hu)⟩)
    have hmeet : (W ∩ (fun z => M (g z)) '' Ann a 1).Nonempty := by
      have hcl : p ∈ closure ((fun z => M (g z)) '' Ann a 1) := by
        have h1 : ContinuousWithinAt (fun z => M (g z)) (Ann a 1) z1 :=
          (hmc z1 hz1c).mono fun z hz => ⟨hz.1.le, hz.2.le⟩
        exact h1.mem_closure_image (subset_closure_ann ha0 ha1 hz1c)
      exact mem_closure_iff.1 hcl W hWo (mem_connectedComponentIn hpZ')
    have himgW : (fun z => M (g z)) '' Ann a 1 ⊆ W := by
      obtain ⟨w, hwW, hwI⟩ := hmeet
      rw [hW, connectedComponentIn_eq hwW]
      exact himg.subset_connectedComponentIn hwI himgZ
    have hOW : Oᶜ ⊆ W := hOc.subset_connectedComponentIn hpO' (compl_subset_compl.2 hZO)
    have hWU : W = U := connectedComponentIn_eq (hOW hpO)
    intro z hz
    rw [← hWU]
    exact himgW (mem_image_of_mem _ hz)
  have hrest : U \ (fun z => M (g z)) '' Ann a 1 ⊆ Oᶜ := by
    rintro p ⟨hpUm, hpn⟩ hpOm
    have hUS : U ⊆ connectedComponentIn Sᶜ pole :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hpU
        fun w hw h => (connectedComponentIn_subset _ _ hw) (hSZ h)
    obtain ⟨y, hy, hyp⟩ := hsurj p hpOm (hUS hpUm)
    have hyH : y ∉ H := by
      intro hyH
      have hyK : y ∉ K0T := by
        rintro (h | ⟨u, hu, h⟩)
        · exact absurd hy.1 (not_lt.2 (mem_closedBall_zero_iff.1 h))
        · have h' : L u = p := by rw [← hyp, ← h]
          exact (connectedComponentIn_subset _ _ hpUm) (h' ▸ hLZ u hu)
      have hyW : y ∈ ball (0 : ℂ) 1 \ K0T := ⟨mem_ball_zero_iff.2 hy.2, hyK⟩
      have hK0Tc : IsClosed K0T := by
        refine isClosed_closedBall.union ?_
        exact (isCompact_Icc.image_of_continuousOn (hβc.mono hTsub)).isClosed
      set V := connectedComponentIn (ball (0 : ℂ) 1 \ K0T) y with hV
      have hVo : IsOpen V := (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      have hVH : V ⊆ H := comp_sub_fill hyW hyH
      have hcVH : closure V ⊆ H := closure_minimal hVH hHc.isClosed
      have hVring : V ⊆ Ann q 1 := by
        intro x hx
        have h1 := connectedComponentIn_subset _ _ hx
        refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
        by_contra h
        exact h1.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
      have hcVcl : closure V ⊆ cAnn q := closure_minimal (fun x hx => ⟨(hVring hx).1.le, (hVring hx).2.le⟩)
        (isClosed_cAnn q)
      have hcVc : IsCompact (closure V) := hHc.of_isClosed_subset isClosed_closure hcVH
      have hfr : ∀ x ∈ closure V, x ∉ V → x ∈ K0T := by
        intro x hx hxV
        by_contra h
        have hxW : x ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHs (hcVH hx), h⟩
        have hxo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) x) :=
          (isOpen_ball.sdiff hK0Tc).connectedComponentIn
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hx _ hxo (mem_connectedComponentIn hxW)
        apply hxV
        rw [hV, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
        exact mem_connectedComponentIn hxW
      set E : Set Sph := M '' V with hE
      have hEo : IsOpen E := by
        have h1 : E = pt '' ((fun y => value (M y)) '' V) := by
          rw [image_image]
          exact image_congr fun x hx => (pt_value (fun h => hpO (h ▸ hMO (hVring hx)))).symm
        rw [h1]
        refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_of_inj hq0 hq1 hMd ?_ V hVring hVo)
        intro x hx z hz h
        refine hMi hx hz ?_
        rw [← pt_value (fun h => hpO (h ▸ hMO hx)), ← pt_value (fun h => hpO (h ▸ hMO hz))]
        exact congrArg pt h
      have hEc : closure E ⊆ M '' closure V :=
        closure_minimal (image_mono subset_closure)
          (hcVc.image_of_continuousOn (hMc.mono hcVcl)).isClosed
      have hUE : U ⊆ E := by
        refine IsPreconnected.subset_left_of_subset_union (u := E) (v := (closure E)ᶜ) hEo
          isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
          ⟨p, hpUm, ⟨y, mem_connectedComponentIn hyW, hyp⟩⟩ isPreconnected_connectedComponentIn
        intro x hx
        by_cases hxc : x ∈ closure E
        · obtain ⟨w, hw, rfl⟩ := hEc hxc
          by_cases hwV : w ∈ V
          · exact Or.inl ⟨w, hwV, rfl⟩
          exfalso
          refine (connectedComponentIn_subset _ _ hx) ?_
          rcases hfr w hw hwV with h | ⟨u, hu, h⟩
          · exact hSZ (hin _ (le_antisymm (mem_closedBall_zero_iff.1 h) (hcVcl hw).1))
          · rw [← h]; exact hLZ u hu
        · exact Or.inr hxc
      obtain ⟨w, hw, h⟩ := hUE hpU
      exact hpO (h ▸ hMO (hVring hw))
    obtain ⟨z, hz, e'⟩ := hgb.surjOn ⟨mem_ball_zero_iff.2 hy.2, hyH⟩
    exact hpn ⟨z, hz, by show M (g z) = p; rw [e']; exact hyp⟩
  -- the ray
  have hat : ∀ s, e.atTip s := fun s => ((he s).2.2.2 s le_rfl).2.1
  have h0tr : ∀ s, (0 : ℂ) ∈ e.trace s := fun s => mem_insert _ _
  have hmono : ∀ s1 s2, s1 ≤ s2 → e.trace s1 ⊆ e.trace s2 := fun s1 s2 h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hstrict : ∀ s1 s2 : ℝ, s1 < s2 → e.trace s1 ≠ e.trace s2 := by
    intro s1 s2 h heq
    have h1 := (hat s1).1
    have h2 := (hat s2).1
    rw [heq] at h1
    have := Lib.N24_5Ray.exp_le_of_reciprocalDisk (h0tr s2) h1 h2
    have := Real.exp_le_exp.1 this
    linarith
  have htip : e.inv t' (cpt (e.w t')) ∈ Z := by
    rw [(hat t').2]
    exact mem_image_of_mem pt (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 le_rfl)))
  have hv : Extended (e.inv t') disc U := (hat t').1.1
  obtain ⟨z0, hz0, hm0, hlim, hseq⟩ := Lib.GrownDriver.exists_corner a (e.w t') (fun z => M (g z)) (e.inv t') U Z Oᶜ
    ha0 ha1 hmc hmi hmU hmp hmd hv hUZ hO.isClosed_compl (disjoint_compl_left.mono_right hZO) hin' hout'
    hrest htip
  refine ⟨z0, hz0, ?_, hlim⟩
  -- the line stops at `T`; the ray goes on, and its later points off the old trace stand in for the line
  have hβ1 : β T ∈ Ann q 1 := by
    refine ⟨?_, mem_ball_zero_iff.1 (hβlt T hTI)⟩
    rw [hnorm, hq]
    exact Real.exp_lt_exp.2 (by linarith)
  have hηc : ContinuousOn e.η (Iic t'') := (he t'').2.2.1
  have hηt : ContinuousAt e.η t' := hηc.continuousAt (Iic_mem_nhds htt)
  have hptc : ContinuousAt (fun v => pt (e.η v)) t' := OnePoint.continuous_coe.continuousAt.comp hηt
  have h1O : pt (e.η t') ∈ O := by rw [hend]; exact hLO T hTI
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hptc.eventually (hO.mem_nhds h1O))
  have hsex : ∀ n : ℕ, ∃ s, t' < s ∧ s ≤ t'' ∧ s ≤ t' + 1 / ((n : ℝ) + 1) ∧ pt (e.η s) ∈ O ∧ e.η s ∉ e.trace t' := by
    intro n
    set r := min t'' (min (t' + 1 / ((n : ℝ) + 1)) (t' + δ / 2)) with hr
    have h1 : t' < r := lt_min htt (lt_min (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (by linarith))
    obtain ⟨s, hs, hsZ⟩ : ∃ s ∈ Ioc t' r, e.η s ∉ e.trace t' := by
      by_contra hcon
      refine hstrict t' r h1 (Subset.antisymm (hmono _ _ h1.le) fun w hw => ?_)
      rcases mem_insert_iff.1 hw with rfl | ⟨v, hv', rfl⟩
      · exact h0tr t'
      rcases le_or_gt v t' with h | h
      · exact mem_insert_of_mem _ (mem_image_of_mem _ h)
      · by_contra hw'
        exact hcon ⟨v, ⟨h, hv'⟩, hw'⟩
    refine ⟨s, hs.1, hs.2.trans (min_le_left _ _), hs.2.trans ((min_le_right _ _).trans (min_le_left _ _)), hδO ?_, hsZ⟩
    have h2 : s ≤ t' + δ / 2 := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [Real.dist_eq, abs_of_pos (by linarith [hs.1])]
    linarith
  choose s hst hs1 hs4 hsO hsZ using hsex
  have hpZ : ∀ n, pt (e.η (s n)) ∉ Z := fun n ⟨w, hw, h⟩ => hsZ n (OnePoint.coe_injective h ▸ hw)
  have hsT : Tendsto s atTop (𝓝 t') := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => t') (h := fun n : ℕ => t' + 1 / ((n : ℝ) + 1))
      tendsto_const_nhds ?_ (fun n => (hst n).le) hs4
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t'
  -- their disc coordinates
  set r : Radial := e.inward t' with hr
  obtain ⟨hWc, hrv, hrl⟩ := Lib.N27_1.MapBack.inward_good_at he t'
  set tn : ℕ → ℝ≥0 := fun n => (s n - t').toNNReal with htn
  have htn' : ∀ n, t' + (tn n : ℝ) = s n := by
    intro n
    rw [htn]
    simp only
    rw [Real.coe_toNNReal _ (by linarith [hst n])]
    ring
  set y : ℕ → ℂ := fun n => r.tip (tn n) with hy
  have hstep : ∀ n, e.inv t' (pt (y n)) = pt (e.η (s n)) := by
    intro n
    have h1 := (((he t'').2.2.2 t' htt.le).2.2.2 (tn n) (by rw [htn']; exact hs1 n)).2.1
    rw [htn'] at h1
    exact h1
  have hytend : Tendsto y atTop (𝓝 (cis (e.w t'))) := by
    have h0 : r.tip 0 = cis (e.w t') := by
      rw [Lib.N27_1.CapTrap.tip_zero hrv hrl]
      congr 1
      show e.w t' - (e.U (t' + ((0 : ℝ≥0) : ℝ)) - e.U t') = e.w t'
      rw [NNReal.coe_zero, add_zero, sub_self, sub_zero]
    have hcont : ContinuousOn r.tip {t : ℝ≥0 | t' + t ≤ t''} := ((he t'').2.2.2 t' htt.le).2.2.1
    have htn0 : Tendsto tn atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => s n - t') atTop (𝓝 0) := by
        simpa using hsT.sub_const t'
      have h2 := (continuous_real_toNNReal.tendsto 0).comp h1
      rwa [Real.toNNReal_zero] at h2
    rw [← h0]
    have h0m : (0 : ℝ≥0) ∈ {t : ℝ≥0 | t' + t ≤ t''} := by
      show t' + ((0 : ℝ≥0) : ℝ) ≤ t''
      rw [NNReal.coe_zero, add_zero]; exact htt.le
    refine (hcont 0 h0m).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨htn0, Eventually.of_forall fun n => ?_⟩)
    show t' + (tn n : ℝ) ≤ t''
    rw [htn']; exact hs1 n
  have hyball : ∀ n, y n ∈ ball (0 : ℂ) 1 := by
    intro n
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (Lib.N27_1.MapBack.tip_norm_le_one hrv hrl _) fun h => hpZ n ?_
    have h1 : pt (y n) ∈ unitCircle := mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h)
    have h2 := Lib.ArcNonconstancy.mapsTo_frontier hv h1
    rw [hstep n] at h2
    by_contra h3
    have hxo : IsOpen (connectedComponentIn Zᶜ (pt (e.η (s n)))) := hZc.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h2.1 _ hxo (mem_connectedComponentIn h3)
    apply h2.2
    rw [hv.1.2.1.1.interior_eq, hU, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
    exact mem_connectedComponentIn h3
  have hzex : ∀ n, ∃ z ∈ Ann a 1, M (g z) = pt (e.η (s n)) := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have h1 : pt (e.η (s n)) ∈ U := by rw [← hstep n]; exact hv.1.2.2.1.mapsTo hdisc
    by_contra h
    exact hrest ⟨h1, fun ⟨z, hz, e'⟩ => h ⟨z, hz, e'⟩⟩ (hsO n)
  choose z hz hzm using hzex
  have hGz : ∀ n, value (InverseOn (e.inv t') disc (M (g (z n)))) = y n := by
    intro n
    have hdisc : pt (y n) ∈ disc := mem_image_of_mem pt (hyball n)
    have hex' : ∃ x, x ∈ disc ∧ e.inv t' x = M (g (z n)) := ⟨pt (y n), hdisc, by rw [hzm n]; exact hstep n⟩
    have h1 := Classical.epsilon_spec (p := fun x => x ∈ disc ∧ e.inv t' x = M (g (z n))) hex'
    have h2 : InverseOn (e.inv t') disc (M (g (z n))) = pt (y n) :=
      hv.1.2.2.1.injOn h1.1 hdisc (h1.2.trans (by rw [hzm n, hstep n]))
    rw [h2]
    rfl
  have hzt : Tendsto z atTop (𝓝 z0) := hseq z hz (hytend.congr fun n => (hGz n).symm)
  have hz0c : z0 ∈ cAnn a := ⟨hz0.ge, hz0.le.trans ha1.le⟩
  have h1 : Tendsto (fun n => g (z n)) atTop (𝓝 (g z0)) :=
    (hgc z0 hz0c).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hzt, Eventually.of_forall fun n => ⟨(hz n).1.le, (hz n).2.le⟩⟩)
  -- the ring map of the old cut is open, so its preimages converge
  have h2 : Tendsto (fun n => g (z n)) atTop (𝓝 (β T)) := by
    rw [_root_.tendsto_nhds]
    intro V hVo hVm
    set V' : Set ℂ := V ∩ Ann q 1 with hV'
    have hV'o : IsOpen V' := hVo.inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    have hV'r : V' ⊆ Ann q 1 := inter_subset_right
    have hEo : IsOpen (M '' V') := by
      have h3 : M '' V' = pt '' ((fun y => value (M y)) '' V') := by
        rw [image_image]
        exact image_congr fun x hx => (pt_value (fun h => hpO (h ▸ hMO (hV'r hx)))).symm
      rw [h3]
      refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (open_of_inj hq0 hq1 hMd ?_ V' hV'r hV'o)
      intro x hx w hw h
      refine hMi hx hw ?_
      rw [← pt_value (fun h => hpO (h ▸ hMO hx)), ← pt_value (fun h => hpO (h ▸ hMO hw))]
      exact congrArg pt h
    have hpT : Tendsto (fun n => pt (e.η (s n))) atTop (𝓝 (M (β T))) := by
      have h3 := hptc.tendsto.comp hsT
      rwa [hend] at h3
    have hmem : M (β T) ∈ M '' V' := mem_image_of_mem M ⟨hVm, hβ1⟩
    refine (hpT.eventually (hEo.mem_nhds hmem)).mono fun n hn => ?_
    obtain ⟨w, hw, h⟩ := hn
    have : w = g (z n) := hMi (hV'r hw) (hgring (hz n)) (h.trans (hzm n).symm)
    show g (z n) ∈ V
    rw [← this]
    exact hw.1
  exact tendsto_nhds_unique h1 h2

end IGBlueprint.Lib.GrownTip
end

section
namespace IGBlueprint.QGrown
open IGBlueprint
section
open Metric Complex IGBlueprint.Lib.N79_1RingEdge

/-- PIECE ring. The ring map of the disc minus the grown hull extends to the closed ring, outer circle one to one, and a
rotation makes it send `1` to `1`. (`goalBoundary_full` on the two complementary discs; local connectivity of the hull.) -/
theorem piece_ring_end (I : AnnularCut) (A : Curve) (T s : ℝ) (f : ℂ → ℂ) (hI : I.marked) (hA : LineData I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hf : RingMap (hullAt I A T) s f) : ∃ g, ClosedRing (hullAt I A T) s g := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  have hK0c : IsConnected (closedBall (0 : ℂ) (q I)) :=
    (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : (closedBall (0 : ℂ) (q I)).Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, -, -, -⟩ := goalFill (closedBall 0 (q I)) (lineProj I A) (fun t => hullAt I A t)
    (isCompact_closedBall _ _) hK0c hK0n (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le)
    (hcont.mono Ico_subset_Icc_self) (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := Lib.GrownRing.exists_closed (q I) T s (lineProj I A) f hq0 hq1 hT.1.le
    (hcont.mono hsub) (fun t ht => hball t (hsub ht)) h0 hH hf
  exact ⟨g, ⟨h1, h2, h3, h4, h5⟩⟩

/-- PIECE region. The new fill lies in the outer region, and the new region is the image of the disc minus the hull. -/
theorem piece_region_end (I J : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) (ho : J.outer = I.outer) (hs : J.stub = stubAfter I (A.part 0 T)) :
    J.fill ⊆ J.outer.region ∧ IsCompact J.fill ∧ J.region = I.map '' (pt '' (ball 0 1 \ hullAt I A T)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  obtain ⟨-, hαre, hαc, -, hfc⟩ := line_carried I A hI hA
  set G : Sph → Sph := I.logPoint ∘ value with hG
  set γ : ℝ → ℂ := lineProj I A with hγ
  set P0 : Set ℂ := closedBall 0 (q I) ∪ γ '' Icc 0 T with hP0
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hsurj : ∀ p ∈ I.region, ∃ y ∈ Ann (q I) 1, M y = p := by
    intro p hp
    obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hext.1.2.2.1.surjOn hp
    exact ⟨y, hy, e⟩
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hMo : ∀ V ⊆ Ann (q I) 1, IsOpen V → IsOpen (M '' V) := by
    intro V hV hVo
    have h := Lib.GrownTip.open_of_inj hq0 hq1 hFd
      (fun x hx y hy h => hFi hx hy (by
        show M x = M y
        rw [← Lib.GrownTip.pt_value (hfinne x hx), ← Lib.GrownTip.pt_value (hfinne y hy)]; exact congrArg pt h)) V hV hVo
    have e : M '' V = pt '' ((fun y => value (M y)) '' V) := by
      rw [image_image]
      exact image_congr fun y hy => (Lib.GrownTip.pt_value (hfinne y (hV hy))).symm
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ h
  -- the old stub and the new one
  set SI : Set Sph := I.stub.trace with hSI
  have hstubfill : SI ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : SI ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hBt : (A.part 0 T).trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2
  have hBA : (A.part 0 T).trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2)
  have hjoin : I.stub.finish = ((A.part 0 T).map G).start := by
    have hst' : (A.part 0 T).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hA.2.1
    rw [Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace A) hBA hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hJt : J.stub.trace = SI ∪ M '' (γ '' Icc 0 T) := by
    rw [hs]
    show (I.stub.join ((A.part 0 T).map G)).trace = _
    rw [Lib.N42_1JoinGeometry.trace_join hjoin, piece_trace_map _ G (hfc.mono hBA), hBt, image_image, image_image]
    rfl
  -- the line in the ring
  have hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t _
    rw [hγ, lineProj, Complex.norm_exp]
    simp
  have hγr : ∀ t ∈ Icc (0 : ℝ) 1, q I ≤ ‖γ t‖ ∧ ‖γ t‖ < 1 := by
    intro t ht
    have h := hαre t ht
    rw [hγn t ht]
    refine ⟨?_, ?_⟩
    · rw [q]; exact Real.exp_le_exp.2 (by linarith [h.1])
    · rw [Real.exp_lt_one_iff]; linarith [h.2]
  have hγT : ∀ t ∈ Icc (0 : ℝ) T, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hT.2⟩
  have hγc : IsCompact (γ '' Icc 0 T) := by
    refine isCompact_Icc.image_of_continuousOn ?_
    exact Complex.continuous_exp.comp_continuousOn
      ((hαc.mono fun t ht => hγT t ht).sub continuousOn_const)
  have hP0c : IsClosed P0 := isClosed_closedBall.union hγc.isClosed
  have hMγ : ∀ t ∈ Icc (0 : ℝ) 1, M (γ t) ∈ SI ∨ (M (γ t) ∈ I.region ∧ γ t ∈ Ann (q I) 1) := by
    intro t ht
    rcases (hγr t ht).1.lt_or_eq with h | h
    · exact Or.inr ⟨hFm ⟨h, (hγr t ht).2⟩, h, (hγr t ht).2⟩
    · exact Or.inl (piece_edge I hI _ h.symm)
  have hJsub : J.stub.trace ⊆ I.outer.region := by
    rw [hJt]
    refine union_subset hstubreg ?_
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases hMγ t (hγT t ht) with h | h
    exacts [hstubreg h, h.1.1]
  have hJc : IsClosed J.stub.trace := (Lib.N19_2.isCompact_trace _).isClosed
  set CJ : Set Sph := connectedComponentIn J.stub.traceᶜ pole with hCJ
  have hpoleout : pole ∉ I.outer.region := pole_notin_region I hI
  have hpoleJ : pole ∈ CJ := mem_connectedComponentIn fun h => hpoleout (hJsub h)
  have hCJo : IsOpen CJ := hJc.isOpen_compl.connectedComponentIn
  have hCJJ : CJ ⊆ J.stub.traceᶜ := connectedComponentIn_subset _ _
  have hCJI : CJ ⊆ connectedComponentIn SIᶜ pole := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn hpoleJ (hCJJ.trans ?_)
    exact compl_subset_compl.2 (hJt ▸ subset_union_left)
  -- the outside of the outer region lies in the new outer component
  have hAnnne : (Ann (q I) 1).Nonempty := by
    obtain ⟨x, hx, -⟩ := Lib.GrownTip.ann_nontrivial hq0 hq1
    exact ⟨x, hx⟩
  set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
  have hregP : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
  have h0P : pt 0 ∈ Pᶜ := by
    obtain ⟨y, hy⟩ := hAnnne
    have h : (connectedComponentIn Pᶜ (pt 0)).Nonempty := ⟨M y, hregP ▸ (hFm hy).1⟩
    exact connectedComponentIn_nonempty_iff.1 h
  have hPc : IsClosed P :=
    (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
  have hPconn : IsConnected P := by
    have htr : ∀ c : Curve, IsConnected c.trace := fun c =>
      (isConnected_Icc zero_le_one).image _ (Lib.N17_2Window.continuous_run c).continuousOn
    refine IsConnected.union ⟨pole, ?_, ?_⟩ (htr _) (htr _)
    · exact hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace _
    · exact hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace _
  have houtside : I.outer.regionᶜ ⊆ CJ := by
    have h1 : IsPreconnected I.outer.regionᶜ := by
      rw [hregP]; exact Lib.GrownTip.isPreconnected_compl_component hPconn hPc (pt 0) h0P
    exact h1.subset_connectedComponentIn hpoleout (compl_subset_compl.2 hJsub)
  have hfillsub : J.fill ⊆ J.outer.region := by
    rw [ho]
    intro p hp
    by_contra h
    exact hp (houtside h)
  have hfillc : IsCompact J.fill := hCJo.isClosed_compl.isCompact
  refine ⟨hfillsub, hfillc, ?_⟩
  have hJreg : J.region = I.outer.region ∩ CJ := by
    show J.outer.region \ CJᶜ = _
    rw [ho, diff_compl]
  have hH : ball (0 : ℂ) 1 \ hullAt I A T = Lib.RingGrowth.outer (ball 0 1) P0 := by
    show ball (0 : ℂ) 1 \ (ball 0 1 \ Lib.RingGrowth.outer (ball 0 1) P0) = _
    exact sdiff_sdiff_eq_self fun x hx => hx.1.1
  have hout : ∀ x ∈ ball (0 : ℂ) 1 \ P0, x ∈ Ann (q I) 1 := by
    intro x hx
    refine ⟨?_, mem_ball_zero_iff.1 hx.1⟩
    by_contra h
    exact hx.2 (Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)))
  have hcompsub : ∀ z, connectedComponentIn (ball (0 : ℂ) 1 \ P0) z ⊆ Ann (q I) 1 := fun z x hx =>
    hout x (connectedComponentIn_subset _ _ hx)
  have hMS : ∀ y ∈ ball (0 : ℂ) 1 \ P0, M y ∉ J.stub.trace := by
    intro y hy h
    have hyA := hout y hy
    have hMy : M y ∈ I.region := hFm hyA
    have hnS : M y ∉ SI := fun h => hMy.2 (hstubfill h)
    rw [hJt] at h
    rcases h with h | ⟨_, ⟨t, ht, rfl⟩, e⟩
    · exact hnS h
    rcases hMγ t (hγT t ht) with h | h
    · exact hnS (e ▸ h)
    · have h2 : γ t = y := hFi h.2 hyA e
      exact hy.2 (Or.inr ⟨t, ht, h2⟩)
  rw [hJreg, hH]
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hpo, hpC⟩
    have hpreg : p ∈ I.region := ⟨hpo, fun h => h (hCJI hpC)⟩
    obtain ⟨z, hz, rfl⟩ := hsurj p hpreg
    refine ⟨pt z, ⟨z, ?_, rfl⟩, rfl⟩
    have hzP : z ∈ ball (0 : ℂ) 1 \ P0 := by
      refine ⟨mem_ball_zero_iff.2 hz.2, ?_⟩
      rintro (h | ⟨t, ht, e⟩)
      · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz.1)
      · exact hCJJ hpC (hJt ▸ Or.inr ⟨z, ⟨t, ht, e⟩, rfl⟩)
    refine ⟨hzP, fun C hC hCD hZC => ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZo : IsOpen Z := (isOpen_ball.sdiff hP0c).connectedComponentIn
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclC : closure Z ⊆ C := closure_minimal hZC hC.isClosed
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := hC.of_isClosed_subset isClosed_closure hclC
    have hMc : IsClosed (M '' closure Z) := (hclc.image_of_continuousOn (hFc.mono hclA)).isClosed
    have hclos : closure (M '' Z) ∩ CJ ⊆ M '' Z := by
      rintro x ⟨hx, hxC⟩
      obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure) hMc hx
      have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 (hCD (hclC hy))
      have hynS : M y ∉ J.stub.trace := hCJJ hxC
      have hyq : q I < ‖y‖ := by
        refine (hclA hy).1.lt_of_ne fun h => hynS ?_
        rw [hJt]; exact Or.inl (piece_edge I hI y h.symm)
      have hyP : y ∈ ball (0 : ℂ) 1 \ P0 := by
        refine ⟨mem_ball_zero_iff.2 hy1, ?_⟩
        rintro (h | h)
        · exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hyq)
        · exact hynS (hJt ▸ Or.inr ⟨y, h, rfl⟩)
      refine ⟨y, ?_, rfl⟩
      -- a component is closed in the open set
      have h1 : IsPreconnected (insert y Z) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
      exact h1.subset_connectedComponentIn (mem_insert_of_mem _ hzZ)
        (insert_subset hyP (connectedComponentIn_subset _ _)) (mem_insert _ _)
    have hsubC : CJ ⊆ M '' Z := by
      have h := isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (hMo Z hZA hZo)
        (s := CJ) (by exact ⟨M z, hpC, z, hzZ, rfl⟩) (by exact hclos)
      exact h
    obtain ⟨y, hy, e⟩ := hsubC hpoleJ
    exact hfinne y (hZA hy) e
  · rintro _ ⟨_, ⟨z, ⟨hzP, hzC⟩, rfl⟩, rfl⟩
    have hzA := hout z hzP
    refine ⟨(hFm hzA).1, ?_⟩
    set Z : Set ℂ := connectedComponentIn (ball (0 : ℂ) 1 \ P0) z with hZ
    have hzZ : z ∈ Z := mem_connectedComponentIn hzP
    have hZA : Z ⊆ Ann (q I) 1 := hcompsub z
    have hclA : closure Z ⊆ cAnn (q I) := by
      refine closure_minimal (hZA.trans fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hclc : IsCompact (closure Z) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      isClosed_closure (hclA.trans fun x hx => mem_closedBall_zero_iff.2 hx.2)
    obtain ⟨y, hy, hy1⟩ : ∃ y ∈ closure Z, y ∉ ball (0 : ℂ) 1 := by
      by_contra h
      push Not at h
      exact hzC (closure Z) hclc h subset_closure
    have hy1' : ‖y‖ = 1 := le_antisymm (hclA hy).2 (not_lt.1 fun h => hy1 (mem_ball_zero_iff.2 h))
    have hMy : M y ∈ CJ := houtside (outer_out I hI y hy1')
    have hcl : M y ∈ closure (M '' Z) := by
      have h1 : ContinuousWithinAt M Z y := (hFc y (hclA hy)).mono (subset_closure.trans hclA)
      exact h1.mem_closure_image hy
    obtain ⟨p, hpC, hpZ⟩ := mem_closure_iff.1 hcl CJ hCJo hMy
    have hZS : M '' Z ⊆ J.stub.traceᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      exact hMS x (connectedComponentIn_subset _ _ hx)
    have hZpre : IsPreconnected (M '' Z) :=
      isPreconnected_connectedComponentIn.image _ (hFc.mono (subset_closure.trans hclA))
    have hU : IsPreconnected (CJ ∪ M '' Z) :=
      isPreconnected_connectedComponentIn.union p hpC hpZ hZpre
    exact hU.subset_connectedComponentIn (Or.inl hpoleJ) (union_subset hCJJ hZS)
      (Or.inr ⟨z, hzZ, rfl⟩)

/-- PIECE driver. The height `d` of the new inner edge at which the ray's own driver reads the tip is read by `Φ` at the
end of the line. (The ray goes on from that corner, and what it does next is the rest of the line.) -/
theorem piece_driver_end (I : AnnularCut) (A : Curve) (T s t' t'' : ℝ) (g Φ : ℂ → ℂ) (e : PlaneRay) (hI : I.marked)
    (hA : LineData I A) (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hs : 0 < s) (hg : ClosedRing (hullAt I A T) s g)
    (hΦ : Lifted I g s Φ) (he : e.generated) (ht' : I.time < t') (h' : stubAfter I (A.part 0 T) = e.prefixTo t')
    (ht'' : t' < t'') (hα0 : 0 < (value (A.run T)).re)
    (hend0 : pt (e.η t') = I.map (pt (Complex.exp (value (A.run T) - I.modulus)))) :
    ∃ d : ℝ, Φ (d * Complex.I) = value (A.part 0 T).finish ∧
      Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
        (𝓝 (cis (e.w t'))) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hjoin : ∀ C : Curve, C.trace ⊆ A.trace → C.start = pt (I.driver * Complex.I) →
      I.stub.finish = (C.map (I.logPoint ∘ value)).start := by
    intro C hC hst
    rw [Lib.N27_4.start_map_eq (Lib.N19_2.isCompact_trace A) hC hfc, hst]
    exact hI.2.2.2.2.2.1.symm
  set B := A.part 0 T with hB
  have hBt : B.trace = A.run '' Icc 0 T := Lib.N15_1.trace_part A le_rfl hT.1.le hT.2
  have hBA : B.trace ⊆ A.trace := by
    rw [hBt]; exact image_mono (Icc_subset_Icc_right hT.2)
  have hBs : B.start = pt (I.driver * Complex.I) := by
    rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBf : value B.finish = α T := by rw [hB, Lib.N31_6.finish_part]
  have hZ : pt '' e.trace t' = I.stub.trace ∪ (fun u => I.map (pt (Complex.exp (α u - I.modulus)))) '' Icc 0 T := by
    rw [← Lib.N27_1.PrefixState.trace_prefixTo he t', ← h', stubAfter,
      Lib.N42_1JoinGeometry.trace_join (hjoin B hBA hBs), piece_trace_map B _ (hfc.mono hBA), hBt, image_image]
    rfl
  -- the old region
  have hext : Extended I.map (pt '' AnnularCut.ring I.modulus) I.region := hI.2.2.2.2.1
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hdisk : Extended I.outer.diskChart disc I.outer.region := hI.1.2.2.2.1
  have hOc : IsPreconnected I.outer.regionᶜ := by
    set P : Set Sph := I.outer.paths.1.trace ∪ I.outer.paths.2.trace with hP
    have hreg : I.outer.region = connectedComponentIn Pᶜ (pt 0) := rfl
    have h0P : pt 0 ∈ Pᶜ := by
      obtain ⟨x, hx⟩ := hdisk.1.2.1.2.nonempty
      rw [hreg] at hx
      exact connectedComponentIn_nonempty_iff.1 ⟨x, hx⟩
    have hPc : IsConnected P := by
      have h1 : pole ∈ I.outer.paths.1.trace := hI.1.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.1
      have h2 : pole ∈ I.outer.paths.2.trace := hI.1.2.1 ▸ Lib.N8_2Arc.finish_mem_trace I.outer.paths.2
      have h3 : ∀ c : Curve, IsConnected c.trace := fun c =>
        (isConnected_Icc zero_le_one).image _ (continuous_run c).continuousOn
      exact IsConnected.union ⟨pole, h1, h2⟩ (h3 _) (h3 _)
    have hPcl : IsClosed P :=
      (Lib.N19_2.isCompact_trace _).isClosed.union (Lib.N19_2.isCompact_trace _).isClosed
    rw [hreg]
    exact Lib.GrownTip.isPreconnected_compl_component hPc hPcl _ h0P
  have hS0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨e0, hg0, hst, -⟩ := hI.2.2.2.2.2.2.2.1
    rw [hst]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg0 _⟩
  have hre : 0 < (α T).re := hα0
  have hend : pt (e.η t') = I.map (pt (Complex.exp (α T - I.modulus))) := hend0
  have htip := Lib.GrownTip.exists_tip_end (m := I.modulus) (a := Real.exp (-s)) (T := T) (t' := t') (t'' := t'')
    (M := fun y => I.map (pt y)) (S := I.stub.trace) (O := I.outer.region) (α := α) (g := g) (e := e) 
    hm hr0 hr1 hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2 hdisk.1.2.1.1 (pole_notin_region I hI) hOc
    hS0 (hstubfill.trans hI.2.1)
    (fun y hy h => ((map_facts I hI).2.1 hy).2 (hstubfill h))
    (fun y hy => ((map_facts I hI).2.1 hy).1)
    (fun p hp hc => by
      have h1 : p ∈ I.region := ⟨hp, fun h => h hc⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, e1⟩ := hext.1.2.2.1.surjOn h1
      exact ⟨y, hy, e1⟩)
    (piece_edge I hI) (outer_out I hI) hαc hαre hαi hT hre hend hH.compact
    hH.sub hg.cont hg.diff hg.bij hg.edge he ht'' hZ
  obtain ⟨z0, hz0, hgz0, hlim⟩ := htip
  -- the height of the preimage of the tip
  set y : ℝ := Complex.arg z0 with hy
  have hyz : Complex.exp ((y : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0] at h1
    rw [sub_eq_add_neg, add_comm, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact h1
  have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have h2 := hΦ.eq _ hyS
  rw [hyz, hgz0] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  set τ : ℂ := (fullTurn : ℂ) * Complex.I with hτ
  have hτ2 : τ = 2 * (π : ℂ) * Complex.I := by rw [hτ, fullTurn]; push_cast; ring
  have hτre : ∀ (n : ℤ) (w : ℂ), (w + n * τ).re = w.re := fun n w => by
    rw [hτ2]; simp
  have hturn : ∀ (n : ℤ) (w : ℂ), w.re ∈ Icc 0 s → Φ (w + n * τ) = Φ w + n * τ := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h3 : w + ((n + 1 : ℤ) : ℂ) * τ = (w + ((n : ℤ) : ℂ) * τ) + τ := by push_cast; ring
      have h4 : (w + ((n : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((n : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      rw [h3, hτ, hΦ.turn _ h4, ← hτ, ih w hw]; push_cast; ring
    | pred n ih =>
      intro w hw
      have h4 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) ∈ cStrip s := by
        show (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ).re ∈ Icc 0 s
        rw [hτre]; exact hw
      have h3 : (w + ((-(n : ℤ) - 1 : ℤ) : ℂ) * τ) + τ = w + ((-(n : ℤ) : ℤ) : ℂ) * τ := by push_cast; ring
      have h5 := hΦ.turn _ h4
      rw [← hτ, h3, ih w hw] at h5
      push_cast at h5 ⊢
      linear_combination -h5
  set d : ℝ := y - k * fullTurn with hd
  have hdy : (d : ℂ) * Complex.I + (k : ℂ) * τ = (y : ℂ) * Complex.I := by
    rw [hd, hτ]; push_cast; ring
  have hdre : ((d : ℂ) * Complex.I).re = 0 := by simp
  have htipd : Φ (d * Complex.I) = α T := by
    have h3 := hturn k (d * Complex.I) (by rw [hdre]; exact ⟨le_rfl, hs.le⟩)
    rw [hdy] at h3
    rw [← hτ2] at hk
    linear_combination hk - h3
  refine ⟨d, by rw [htipd, hBf], ?_⟩
  have hdz : Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)) = z0 := by
    rw [← hyz, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-k, ?_⟩
    rw [← hτ2, ← hdy]; push_cast; ring
  have hmem : ∀ w : ℂ, w.re ∈ Ioo 0 s → Complex.exp (w - (s : ℂ)) ∈ Ann (Real.exp (-s)) 1 := by
    intro w hw
    have h : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [h]; exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [h, Real.exp_lt_one_iff]; linarith [hw.2]
  have h3 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝[Ann (Real.exp (-s)) 1] z0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have h4 : Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ))) (𝓝 ((d : ℂ) * Complex.I))
        (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
      (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).tendsto _
    rw [hdz] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine (hlim.comp h3).congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  show value (InverseOn (e.inv t') disc (I.map (pt (g (Complex.exp (w - (s : ℂ)))))))
    = value (e.j t' (I.logPoint (Φ w)))
  have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
  show _ = value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))))
  rw [h5]
  rfl

/-- PIECE arms. With the tip read at the ray's own corner `d`, the force mark has a height `F` of `[d, d + 2π]` such that
the two parts of the new inner edge are read into the two sides of the slit. -/
theorem piece_arms_end (I : AnnularCut) (A : Curve) (T s : ℝ) (g Φ : ℂ → ℂ) (hI : I.marked) (hsep : I.separated)
    (hA : LineData I A) (hD : Driven I A) (hT : T ∈ Ioc (0 : ℝ) 1) (hH : Hull (hullAt I A T)) (hs : 0 < s)
    (hg : ClosedRing (hullAt I A T) s g) (hΦ : Lifted I g s Φ) (e : PlaneRay) (t' d : ℝ) (he : e.generated)
    (h' : stubAfter I (A.part 0 T) = e.prefixTo t') (htip : Φ (d * Complex.I) = value (A.part 0 T).finish)
    (hread : Tendsto (fun w => value (e.j t' (I.logPoint (Φ w)))) (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I))
      (𝓝 (cis (e.w t')))) :
    ∃ F : ℝ, F - d ∈ Icc 0 fullTurn ∧ Arms I (A.part 0 T) Φ d F := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  have hr0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hr1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  obtain ⟨hFc, hFm, hFi, hFd⟩ := map_facts I hI
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set M : ℂ → Sph := fun y => I.map (pt y) with hM
  set β : ℝ → ℂ := fun u => Complex.exp (α u - I.modulus) with hβ
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hfinne : ∀ y ∈ Ann (q I) 1, M y ≠ pole := fun y hy h => pole_notin_region I hI (h ▸ (hFm hy).1)
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2⟩
  have hsubT : Icc (0 : ℝ) T ⊆ Icc 0 1 := Icc_subset_Icc_right hT.2
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (A.part 0 u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((A.part 0 u).map G).start := by
    intro u hu
    have hst' : (A.part 0 u).start = pt (I.driver * Complex.I) := by
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).finish = M (β u) := by
    intro u hu
    show (I.stub.join ((A.part 0 u).map G)).finish = M (β u)
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu), Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M (β u)
    rw [Lib.N31_6.finish_part]
    rfl
  have htr : ∀ u ∈ Icc (0 : ℝ) 1, (stubAfter I (A.part 0 u)).trace
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u := by
    intro u hu
    rw [stubAfter, Lib.N42_1JoinGeometry.trace_join (hjoin u hu), piece_trace_map _ _ (hfc.mono (hBA u hu)),
      hBt u hu, image_image]
    rfl
  -- the points of the line
  have hβn : ∀ u, ‖β u‖ = Real.exp ((α u).re - I.modulus) := fun u => by
    simp only [hβ, Complex.norm_exp]; simp
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M (β u) ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · have hring : β u ∈ Ann (q I) 1 := by
        refine ⟨?_, ?_⟩
        · rw [hβn, q]; exact Real.exp_lt_exp.2 (by linarith)
        · rw [hβn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
      exact hfinne _ hring h
    · have hn : ‖β u‖ = q I := by rw [hβn, q, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 ∈ Icc (0 : ℝ) T, ∀ u2 ∈ Icc (0 : ℝ) T, u1 < u2 →
      ∃ u ∈ Icc u1 u2, M (β u) ≠ M (β u1) := by
    intro u1 h1 u2 h2 h12
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1.1 (h2.2.trans hT.2)
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc hFi hFd
      (fun y hy h => hfinne y hy h) h12 (hαc.mono hsub) (hαi.mono hsub) (fun u hu => hαre u (hsub hu))
      (hMfin u1 (hsubT h1)) h
  -- the stub is not a point
  have hstub0 : ¬ I.stub.trace ⊆ {pt 0} := by
    intro h1
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => h1 (piece_edge I hI y hy)
    set γ : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hγ
    have hγre : ∀ u : ℝ, (γ u).re = 0 := fun u => by simp [hγ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := γ) (T := 0) (τ := 1) (c := pt 0) hm
      hFc hFi hFd (fun y hy h => hfinne y hy h) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hγ] using this)
      (fun u _ => by rw [hγre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hγ]))
  -- every cut of the line up to `T` is a prefix of the given ray
  have hC : (e.prefixTo t').trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← h']; exact htr T hTI
  have hC0 : ¬ (e.prefixTo t').trace ⊆ {pt 0} := fun h =>
    hstub0 (subset_union_left.trans (hC ▸ h))
  have hpre : ∀ D : Curve, D.Prefix (e.prefixTo t') → ¬ D.trace ⊆ {pt 0} → ∃ s, D = e.prefixTo s := by
    rintro D ⟨x, hx, hxD⟩ hD0
    have hx0 : 0 < x := by
      refine hx.1.lt_of_ne fun h => hD0 ?_
      rw [← hxD, ← h, Lib.N15_1.trace_part _ le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
      have h3 : (e.prefixTo t').run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo he t'
      rw [h3]
    obtain ⟨s, -, hsx⟩ := ray_cut' he t' x ⟨hx0, hx.2⟩ hC0
    exact ⟨s, hxD.symm.trans hsx⟩
  have hcut : ∀ u ∈ Icc (0 : ℝ) T, ∃ s, pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
      pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u hu
    have hu1 : u ∈ Icc (0 : ℝ) 1 := hsubT hu
    have of : ∀ D : Curve, ∀ s, D = e.prefixTo s → D.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u →
        D.finish = M (β u) → pt '' e.trace s = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧
          pt (e.η s) = M (β u) := by
      intro D s h1 h2 h3
      rw [h1] at h2 h3
      rw [Lib.N27_1.PrefixState.trace_prefixTo he s] at h2
      rw [Lib.N27_1.PrefixState.finish_prefixTo he s] at h3
      exact ⟨h2, h3⟩
    rcases hu.1.eq_or_lt with h0 | h0
    · -- the stub itself
      subst h0
      have h00 : I.stub.finish = M (β 0) := by
        have hα0 : α 0 = I.driver * Complex.I := by
          have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
          show value (A.run 0) = _
          rw [h1]; rfl
        rw [← hI.2.2.2.2.2.1]
        show I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus))) = I.map (pt (Complex.exp (α 0 - I.modulus)))
        rw [hα0]
      have hstub : I.stub.trace = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
        show M (β 0) ∈ I.stub.trace
        rw [← h00]; exact Lib.N8_2Arc.finish_mem_trace I.stub
      obtain ⟨s0, hs0⟩ := hpre I.stub (by rw [← h']; exact Lib.N10_9Fin.prefix_join (hjoin T hTI)) hstub0
      obtain ⟨h1, h2⟩ := of I.stub s0 hs0 hstub h00
      exact ⟨s0, h1, h2, fun h => absurd h (ne_of_lt hT.1)⟩
    · have hpref : (stubAfter I (A.part 0 u)).Prefix (e.prefixTo t') := by
        rw [← h']
        rcases hu.2.eq_or_lt with h | huv'
        · rw [h]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
        set R : Curve := A.part u T with hR
        have hRA : R.trace ⊆ A.trace := by
          rw [hR, Lib.N15_1.trace_part A h0.le hu.2 hT.2]; exact image_mono (Icc_subset_Icc h0.le hT.2)
        have hBR : (A.part 0 u).finish = R.start := by
          rw [hR, Lib.N31_6.finish_part, Lib.N31_6.start_part]
        have hsplit : A.part 0 T = (A.part 0 u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' hT.2).symm
        have hGBR : ((A.part 0 u).map G).finish = (R.map G).start := by
          rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu1) hfc,
            Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
        have hsj : stubAfter I (A.part 0 T) = (stubAfter I (A.part 0 u)).join (R.map G) := by
          show I.stub.join ((A.part 0 T).map G) = (I.stub.join ((A.part 0 u).map G)).join (R.map G)
          rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu1) hRA hfc hBR,
            ← Lib.N8_2Arc.join_assoc (hjoin u hu1) hGBR]
        rw [hsj]
        exact Lib.N10_9Fin.prefix_join (by
          show (I.stub.join ((A.part 0 u).map G)).finish = _
          rw [Lib.N1_1.join_finish _ _ (hjoin u hu1)]; exact hGBR)
      obtain ⟨su, hsu⟩ := hpre _ hpref fun h => hstub0 (subset_union_left.trans (htr u hu1 ▸ h))
      obtain ⟨h1, h2⟩ := of _ su hsu (htr u hu1) (hfin u hu1)
      refine ⟨su, h1, h2, fun h => ray_time he ?_⟩
      rw [← hsu, h]; exact h'
  have hcut' : ∀ u : ℝ, ∃ s, u ∈ Icc (0 : ℝ) T → pt '' e.trace s
      = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 u ∧ pt (e.η s) = M (β u) ∧ (u = T → s = t') := by
    intro u
    by_cases h : u ∈ Icc (0 : ℝ) T
    · obtain ⟨su, hsu⟩ := hcut u h; exact ⟨su, fun _ => hsu⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose σ hσ using hcut'
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.1.le
  have hTT : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT.1.le
  have hσT : σ T = t' := (hσ T hTT).2.2 rfl
  have hK0 : pt '' e.trace (σ 0) = I.stub.trace := by
    rw [(hσ 0 h0T).1, Icc_self, image_singleton, union_singleton, insert_eq_of_mem]
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    have h2 : M (β 0) = I.stub.finish := by
      rw [← hI.2.2.2.2.2.1]
      show I.map (pt (Complex.exp (value (A.run 0) - I.modulus))) = I.map (pt (Complex.exp (I.driver * Complex.I - I.modulus)))
      rw [h1]; rfl
    rw [h2]; exact Lib.N8_2Arc.finish_mem_trace I.stub
  have hKt : pt '' e.trace t' = I.stub.trace ∪ (fun v => M (β v)) '' Icc 0 T := by
    rw [← hσT]; exact (hσ T hTT).1
  -- the ring map of the grown hull
  set K0T : Set ℂ := closedBall 0 (q I) ∪ lineProj I A '' Icc 0 T with hK0T
  have hHK := hH
  have hK0H : K0T ∩ ball 0 1 ⊆ hullAt I A T := fun x hx => ⟨hx.2, fun h => h.1.2 hx.1⟩
  have hgring : MapsTo g (Ann (Real.exp (-s)) 1) (Ann (q I) 1) := by
    intro z hz
    have h1 := hg.bij.mapsTo hz
    refine ⟨?_, mem_ball_zero_iff.1 h1.1⟩
    by_contra h
    exact h1.2 (hK0H ⟨Or.inl (mem_closedBall_zero_iff.2 (not_lt.1 h)), h1.1⟩)
  have hcAc : ∀ r : ℝ, closure (Ann r 1) ⊆ cAnn r := fun r =>
    closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hgcl : MapsTo g (cAnn (Real.exp (-s))) (cAnn (q I)) := by
    intro z hz
    have h1 := hgring.closure_of_continuousOn (hg.cont.mono (hcAc _)) (Lib.GrownRing.subset_closure_ann hr0 hr1 hz)
    exact hcAc _ h1
  set J : AnnularCut := { I with stub := stubAfter I (A.part 0 T) } with hJ
  have hJr := (piece_region_end I J A T hI hA hD hT rfl rfl).2.2
  have hU1 : MapsTo (fun z => M (g z)) (Ann (Real.exp (-s)) 1) (unboundedComp (e.trace t')) := by
    intro z hz
    have h1 : M (g z) ∈ J.region := by
      rw [hJr]; exact ⟨pt (g z), ⟨g z, hg.bij.mapsTo hz, rfl⟩, rfl⟩
    have h2 : M (g z) ∈ connectedComponentIn J.stub.traceᶜ pole := not_not.1 h1.2
    have h3 : J.stub.trace = pt '' e.trace t' := by
      show (stubAfter I (A.part 0 T)).trace = _
      rw [h', Lib.N27_1.PrefixState.trace_prefixTo he t']
    rw [h3] at h2
    exact h2
  have hβc : ContinuousOn (lineProj I A) (Icc 0 T) :=
    Complex.continuous_exp.comp_continuousOn ((hαc.mono hsubT).sub continuousOn_const)
  have hin1 : ∀ z : ℂ, ‖z‖ = Real.exp (-s) → M (g z) ∉ unboundedComp (e.trace t') := by
    intro z hz hU
    have hzc : z ∈ cAnn (Real.exp (-s)) := ⟨hz.ge, hz.le.trans hr1.le⟩
    obtain ⟨h1, h2⟩ := Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz
    have h3 : g z ∈ K0T := by
      by_contra h3
      have hW : g z ∈ ball (0 : ℂ) 1 \ K0T := ⟨hHK.sub h1, h3⟩
      have hK0Tc : IsClosed K0T :=
        isClosed_closedBall.union (isCompact_Icc.image_of_continuousOn hβc).isClosed
      have hVo : IsOpen (connectedComponentIn (ball (0 : ℂ) 1 \ K0T) (g z)) :=
        (isOpen_ball.sdiff hK0Tc).connectedComponentIn
      obtain ⟨w, hwV, hwH⟩ := mem_closure_iff.1 h2 _ hVo (mem_connectedComponentIn hW)
      exact hwH.2 (Lib.GrownTip.comp_sub_fill hW h1 hwV)
    have h4 : M (g z) ∈ pt '' e.trace t' := by
      rw [hKt]
      rcases h3 with h3 | ⟨u, hu, h3⟩
      · refine Or.inl (piece_edge I hI _ (le_antisymm (mem_closedBall_zero_iff.1 h3) (hgcl hzc).1))
      · exact Or.inr ⟨u, hu, congrArg M h3⟩
    exact connectedComponentIn_subset _ _ hU h4
  -- the lift on the inner edge
  have hΦr : ∀ y : ℝ, (Φ (y * Complex.I)).re ∈ Ico 0 I.modulus := by
    intro y
    have hyS : ((y : ℂ) * Complex.I) ∈ cStrip s := by
      show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 := hΦ.eq _ hyS
    have hz : ‖Complex.exp ((y : ℂ) * Complex.I - s)‖ = Real.exp (-s) := by
      rw [Complex.norm_exp]; simp
    have h2 := (Lib.GrownTip.inner_to_hull hr0 hr1 hHK.compact hg.cont hg.diff hg.bij hg.edge hz).1
    have h3 := hgcl (show Complex.exp ((y : ℂ) * Complex.I - s) ∈ cAnn (Real.exp (-s)) from
      ⟨hz.ge, hz.le.trans hr1.le⟩)
    have h4 := mem_ball_zero_iff.1 (hHK.sub h2)
    have h5 : ‖g (Complex.exp ((y : ℂ) * Complex.I - s))‖ = Real.exp ((Φ (y * Complex.I)).re - I.modulus) := by
      rw [← h1, Complex.norm_exp]; simp
    rw [h5, Real.exp_lt_one_iff] at h4
    have h6 := h3.1
    rw [h5, q, Real.exp_le_exp] at h6
    exact ⟨by linarith, by linarith⟩
  have hread' : Tendsto (fun w => value (InverseOn (e.inv t') disc (M (g (Complex.exp (w - s))))))
      (𝓝[Complex.re ⁻¹' Ioo 0 s] (d * Complex.I)) (𝓝 (cis (e.w t'))) := by
    refine hread.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
    have h5 := hΦ.eq w (show w.re ∈ Icc 0 s from Ioo_subset_Icc_self hw)
    show value (e.j t' (I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ)))))) = _
    rw [h5]
    rfl
  have htip' : Φ (d * Complex.I) = α T := by
    rw [htip, Lib.N31_6.finish_part]
  have hα0 : α 0 = I.driver * Complex.I := by
    have h1 : A.run 0 = pt (I.driver * Complex.I) := hAs
    show value (A.run 0) = _
    rw [h1]; rfl
  have hf : I.force - I.driver ∈ Icc 0 (2 * π) := Ioo_subset_Icc_self hsep
  obtain ⟨F, hF, h1, h2⟩ := Lib.N79_Arms.arms e he (σ 0) t' I.modulus s T I.driver I.force d M g Φ α σ hm hs hT.1
    hFc hFi hFd hfinne
    (fun z hz => by
      show M z ∈ connectedComponentIn (pt '' e.trace (σ 0))ᶜ pole
      rw [hK0]; exact not_not.1 (hFm hz).2)
    (fun z hz => by rw [hK0]; exact piece_edge I hI z hz)
    hg.cont hg.diff hg.bij.injOn hgring hgcl hU1 hin1 hΦ.cont (fun w hw => hΦ.eq w hw) hΦr hread' htip'
    (hαc.mono hsubT) (fun u hu => hαre u (hsubT hu)) hα0 rfl hσT
    (fun u hu => by rw [hK0]; exact (hσ u hu).1)
    (fun u hu => (hσ u hu).2.1) hmoves hf
  -- the two arms
  refine ⟨F, hF, ?_⟩
  set B := A.part 0 T with hB
  have hBs : B.start = pt (I.driver * Complex.I) := by rw [hB, Lib.N31_6.start_part]; exact hAs
  have hBpt : ∀ p ∈ B.trace, ∃ z, p = pt z := by
    intro p hp
    rw [hBt T hTI] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨α u, hpt u (hsubT hu)⟩
  have hBmem : ∀ u ∈ Icc (0 : ℝ) T, pt (α u) ∈ B.trace := fun u hu => by
    rw [hBt T hTI, ← hpt u (hsubT hu)]
    exact mem_image_of_mem _ hu
  have hdc : Continuous (deck 1) := by
    unfold deck; fun_prop
  have hdB : ContinuousOn (atInfinity (deck 1)) B.trace := contOn_atInf hdc hBpt
  have hj1 : ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).finish = B.start := by
    rw [hBs]; exact (edge_line _ _).2
  have hj2 : ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).finish
      = (AnnularCut.liftShift B 1).start := by
    rw [(edge_line _ _).2, AnnularCut.liftShift, Lib.N7_4.start_map_of_continuousOn (Lib.N19_2.isCompact_trace B)
      Subset.rfl hdB, hBs]
    show pt _ = pt (deck 1 (I.driver * Complex.I))
    congr 1
    unfold deck; push_cast; ring
  have hp1 : (I.pieces B true).1
      = ((linePiece I.force I.driver).map (atInfinity (fun z => z * Complex.I))).join B := rfl
  have hp2 : (I.pieces B true).2
      = ((linePiece I.force (I.driver + fullTurn)).map (atInfinity (fun z => z * Complex.I))).join
        (AnnularCut.liftShift B 1) := rfl
  have ht1 := Lib.N42_1JoinGeometry.trace_join hj1
  have ht2 := Lib.N42_1JoinGeometry.trace_join hj2
  constructor
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp1, ht1]
    rcases h1 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · rw [h]; exact Or.inr (hBmem u hu)
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc' hx))
  · intro y hy
    refine ⟨Φ (y * Complex.I), ?_, rfl⟩
    rw [hp2, ht2]
    rcases h2 y hy with ⟨u, hu, h⟩ | ⟨x, hx, h⟩
    · refine Or.inr ?_
      rw [AnnularCut.liftShift, trace_map' _ _ hdB]
      refine ⟨pt (α u), hBmem u hu, ?_⟩
      show pt (deck 1 (α u)) = pt (Φ (y * Complex.I))
      congr 1
      rw [h]; unfold deck fullTurn; push_cast; ring
    · rw [h]; exact Or.inl (edge_mem (Icc_subset_uIcc hx))

theorem piece_stub_end (I : AnnularCut) (A : Curve) (T : ℝ) (hI : I.marked) (hA : LineData I A) (hD : Driven I A)
    (hT : T ∈ Ioc (0 : ℝ) 1) : ∃ t' > I.time,
      (∃ e : PlaneRay, e.generated ∧ stubAfter I (A.part 0 T) = e.prefixTo t') ∧
      I.stub.StrictPrefix (stubAfter I (A.part 0 T)) ∧
      (stubAfter I (A.part 0 T)).finish = I.logPoint (value (A.part 0 T).finish) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  obtain ⟨e, hg, hst, t'', ht'', h''⟩ := hD
  obtain ⟨hpt, hαre, hαc, hαi, hfc⟩ := line_carried I A hI hA
  set α : ℝ → ℂ := fun u => value (A.run u) with hα
  set G : Sph → Sph := I.logPoint ∘ value with hG
  have hFc := (map_facts I hI).1
  have hAs : A.start = pt (I.driver * Complex.I) := hA.2.1.trans (by rfl)
  set B : ℝ → Curve := fun u => A.part 0 u with hB
  have hBt : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace = A.run '' Icc 0 u := fun u hu =>
    Lib.N15_1.trace_part A le_rfl hu.1 hu.2
  have hBA : ∀ u ∈ Icc (0 : ℝ) 1, (B u).trace ⊆ A.trace := fun u hu => by
    rw [hBt u hu]; exact image_mono (Icc_subset_Icc_right hu.2)
  have hAc : IsCompact A.trace := Lib.N19_2.isCompact_trace A
  have hjoin : ∀ u ∈ Icc (0 : ℝ) 1, I.stub.finish = ((B u).map G).start := by
    intro u hu
    have hst' : (B u).start = pt (I.driver * Complex.I) := by
      show (A.part 0 u).start = _
      rw [Lib.N31_6.start_part]; exact hAs
    rw [Lib.N7_4.start_map_of_continuousOn hAc (hBA u hu) hfc, hst']
    exact hI.2.2.2.2.2.1.symm
  set M : ℝ → Sph := fun u => I.map (pt (Complex.exp (α u - I.modulus))) with hM
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, (I.stub.join ((B u).map G)).finish = M u := by
    intro u hu
    rw [Lib.N1_1.join_finish _ _ (hjoin u hu),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc]
    show G (A.part 0 u).finish = M u
    rw [Lib.N31_6.finish_part]
    rfl
  -- where the points of the line go
  have hring : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (α u).re → Complex.exp (α u - I.modulus) ∈ Ann (q I) 1 := by
    intro u hu h
    have hn : ‖Complex.exp (α u - I.modulus)‖ = Real.exp ((α u).re - I.modulus) := by rw [Complex.norm_exp]; simp
    refine ⟨?_, ?_⟩
    · rw [hn, q]; exact Real.exp_lt_exp.2 (by linarith)
    · rw [hn, Real.exp_lt_one_iff]; linarith [(hαre u hu).2]
  have hstubfill : I.stub.trace ⊆ I.fill := fun p hp h => connectedComponentIn_subset _ _ h hp
  have hstubreg : I.stub.trace ⊆ I.outer.region := hstubfill.trans hI.2.1
  have hMfin : ∀ u ∈ Icc (0 : ℝ) 1, M u ≠ pole := by
    intro u hu h
    have hnp := pole_notin_region I hI
    rcases (hαre u hu).1.lt_or_eq with h0 | h0
    · exact hnp (h ▸ ((map_facts I hI).2.1 (hring u hu h0)).1)
    · have hn : ‖Complex.exp (α u - I.modulus)‖ = q I := by
        rw [Complex.norm_exp, q]; congr 1; rw [Complex.sub_re, Complex.ofReal_re, ← h0, zero_sub]
      exact hnp (h ▸ hstubreg (piece_edge I hI _ hn))
  have hmoves : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 < u2 → u2 ≤ 1 → ∀ c : Sph, c ≠ pole → ∃ u ∈ Icc u1 u2, M u ≠ c := by
    intro u1 u2 h1 h12 h2 c hc
    by_contra h
    push Not at h
    have hsub : Icc u1 u2 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h1 h2
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := α) hm hFc
      (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) h12 (hαc.mono hsub)
      (hαi.mono hsub) (fun u hu => hαre u (hsub hu)) hc h
  -- the whole line, and the order of the cuts
  have hX1 : I.stub.join ((B 1).map G) = e.prefixTo t'' := by
    have : B 1 = A := Lib.StrongMarkov.part_zero_one' A
    rw [this]; exact h''
  set C : Curve := e.prefixTo t'' with hCdef
  have hCne : C.start ≠ C.finish := by
    have h1 : C.start = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
    have h2 : C.finish = M 1 := by rw [← hX1]; exact hfin 1 (right_mem_Icc.2 zero_le_one)
    have h3 : (0 : ℝ) < (α 1).re := by
      have hfs : A.finish ∈ I.strip := hA.2.2.1
      obtain ⟨w, hw, ew⟩ := hfs
      have : α 1 = w := by
        show value A.finish = w
        rw [← ew]; rfl
      rw [this]; exact hw.1
    have h4 : M 1 ∈ I.region := (map_facts I hI).2.1 (hring 1 (right_mem_Icc.2 zero_le_one) h3)
    have h5 : pt 0 ∈ I.stub.trace := by
      rw [hst]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, Lib.N27_1.PrefixState.start_prefixTo hg _⟩
    rw [h1, h2]
    intro h
    exact h4.2 (h ▸ hstubfill h5)
  have hLcC : 0 < Lib.N1_1.Lc C := Lib.N1_1.Lc_pos_of_ne hCne
  have hmono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      (I.stub.join ((B u).map G)).Prefix (I.stub.join ((B v).map G)) := by
    intro u v h0 huv h1
    rcases huv.eq_or_lt with rfl | huv'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, Lib.StrongMarkov.part_zero_one' _⟩
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨h0.le, huv.trans h1⟩
    set R : Curve := A.part u v with hR
    have hRA : R.trace ⊆ A.trace := by
      rw [hR, Lib.N15_1.trace_part A h0.le huv h1]; exact image_mono (Icc_subset_Icc h0.le h1)
    have hBR : (B u).finish = R.start := by
      rw [hR]; show (A.part 0 u).finish = _; rw [Lib.N31_6.finish_part, Lib.N31_6.start_part]
    have hsplit : B v = (B u).join R := (Lib.N14_1.join_prefix_tail hA.1 h0 huv' h1).symm
    have hGBR : ((B u).map G).finish = (R.map G).start := by
      rw [Lib.N7_4.finish_map_of_continuousOn hAc (hBA u hu) hfc, Lib.N7_4.start_map_of_continuousOn hAc hRA hfc, hBR]
    have hsj : I.stub.join ((B v).map G) = (I.stub.join ((B u).map G)).join (R.map G) := by
      rw [hsplit, Lib.N7_4.map_join_eq hAc (hBA u hu) hRA hfc hBR,
        ← Lib.N8_2Arc.join_assoc (hjoin u hu) hGBR]
    rw [hsj]
    exact Lib.N10_9Fin.prefix_join (by rw [Lib.N1_1.join_finish _ _ (hjoin u hu)]; exact hGBR)
  have hcut : ∀ u ∈ Ioc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) := by
    intro u hu
    have h := hmono u 1 hu.1 hu.2 le_rfl
    rw [hX1] at h
    exact h
  have hstubC : I.stub.Prefix C := by
    have h := Lib.N10_9Fin.prefix_join (hjoin 1 (right_mem_Icc.2 zero_le_one))
    rw [hX1] at h
    exact h
  obtain ⟨x0, hx0, ex0⟩ := hstubC
  have hstubne : I.stub.start ≠ I.stub.finish ∨ 0 < x0 := by
    refine Or.inr (hx0.1.lt_of_ne fun h => ?_)
    -- a stub of one point would make the old map constant on its inner circle
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  have hx0pos : 0 < x0 := by
    refine hx0.1.lt_of_ne fun h => ?_
    have h1 : I.stub.trace = {pt 0} := by
      have h2 : I.stub.trace = C.run '' Icc 0 0 := by
        rw [← ex0, ← h]; exact Lib.N15_1.trace_part C le_rfl le_rfl zero_le_one
      have h3 : C.run 0 = pt 0 := Lib.N27_1.PrefixState.start_prefixTo hg t''
      rw [h2, Icc_self, image_singleton, h3]
    have hM0 : ∀ y : ℂ, ‖y‖ = q I → I.map (pt y) = pt 0 := fun y hy => by
      have := piece_edge I hI y hy
      rw [h1] at this
      exact this
    set β : ℝ → ℂ := fun u => (u : ℂ) * Complex.I with hβ
    have hβre : ∀ u : ℝ, (β u).re = 0 := fun u => by simp [hβ]
    exact Lib.GrownTip.not_const_on_line (M := fun y => I.map (pt y)) (α := β) (T := 0) (τ := 1) (c := pt 0) hm
      hFc (map_facts I hI).2.2.1 (map_facts I hI).2.2.2
      (fun y hy h => pole_notin_region I hI (h ▸ ((map_facts I hI).2.1 hy).1)) one_pos
      (by fun_prop) (fun a _ b _ hab => by
        have := congrArg Complex.im hab
        simpa [hβ] using this)
      (fun u _ => by rw [hβre]; exact ⟨le_rfl, hm⟩) (OnePoint.coe_ne_infty _)
      (fun u _ => hM0 _ (by rw [Complex.norm_exp, q]; simp [hβ]))
  obtain ⟨x1, hx1, ex1⟩ := hcut T ⟨hT.1, hT.2⟩
  have hfinC : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, C.part 0 x = I.stub.join ((B u).map G) → (C.part 0 x).finish = M u :=
    fun x u hu h => by rw [h]; exact hfin u hu
  -- the stub is a strict part of the lengthened stub
  have h01 : x0 < x1 := by
    have h1 : I.stub.finish ≠ pole := fun h => by
      have h2 : I.stub.finish ∈ I.stub.trace := Lib.N8_2Arc.finish_mem_trace I.stub
      exact pole_notin_region I hI (h ▸ hstubreg h2)
    obtain ⟨u, hu, hne⟩ := hmoves (T / 2) T (by linarith [hT.1]) (by linarith [hT.1]) hT.2 _ h1
    have hu0 : 0 < u := lt_of_lt_of_le (by linarith [hT.1]) hu.1
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, hu.2.trans hT.2⟩
    obtain ⟨x, hx, ex⟩ := hcut u ⟨hu0, hu1.2⟩
    have hx0x : x0 ≤ x := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx0 hx ?_
      rw [ex0, ex]
      have h := Lib.N10_9Fin.prefix_join (hjoin u hu1)
      exact h
    have hxx1 : x ≤ x1 := by
      refine Lib.StrongMarkov.le_of_prefix_part hLcC hx hx1 ?_
      rw [ex, ex1]
      exact hmono u T hu0 hu.2 hT.2
    refine lt_of_lt_of_le (hx0x.lt_of_ne fun h => hne ?_) hxx1
    have h2 : C.part 0 x0 = C.part 0 x := by rw [h]
    rw [← hfinC x u hu1 ex, ← h2, ex0]
  have hx1pos : 0 < x1 := hx0pos.trans h01
  obtain ⟨s0, s1, hs01, -, es0, es1⟩ := ray_cut hg t'' hCne ⟨hx0pos, hx0.2⟩ ⟨hx1pos, hx1.2⟩ h01
  have hIt : I.time = s0 := ray_time hg (hst.symm.trans (ex0.symm.trans es0))
  have hXT : stubAfter I (A.part 0 T) = e.prefixTo s1 := ex1.symm.trans es1
  refine ⟨s1, by rw [gt_iff_lt, hIt]; exact hs01, ⟨e, hg, hXT⟩, ⟨?_, ?_⟩, ?_⟩
  · exact Lib.N10_9Fin.prefix_join (hjoin T ⟨hT.1.le, hT.2⟩)
  · intro h
    have h1 : I.time = s1 := ray_time hg (hst.symm.trans (h.trans hXT))
    rw [hIt] at h1
    exact (ne_of_lt hs01) h1
  · show (I.stub.join ((B T).map G)).finish = I.logPoint (value (A.part 0 T).finish)
    rw [Lib.N1_1.join_finish _ _ (hjoin T ⟨hT.1.le, hT.2⟩),
      Lib.N7_4.finish_map_of_continuousOn hAc (hBA T ⟨hT.1.le, hT.2⟩) hfc]
    rfl

end
end IGBlueprint.QGrown
end
end
end

/-! ### ModulusAlong: part ModulusEnd -/
section

/-! PART `ModulusAlong` of CutStop (node 79.1): along a driven line the modulus of the grown cut falls
strictly and continuously, and the cut grown up to `v` has modulus `s` exactly when `m v = s`. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.CutRoute

open IGBlueprint

/-- `ModulusAlong` up to the whole line, `v = 1` included, and at every value `s`. -/
def ModulusAlongWhole (I : AnnularCut) : Prop := ∀ A : Curve, LineData I A → Driven I A →
  ∃ m : ℝ → ℝ, ContinuousOn m (Icc 0 1) ∧ StrictAntiOn m (Icc 0 1) ∧ m 0 = I.modulus ∧
    ∀ v ∈ Ioc (0 : ℝ) 1, ∀ s : ℝ, ((∃ J, Grown I (A.part 0 v) s J) ↔ m v = s)


open IGBlueprint.QGrown in
/-- The cut grown up to the time `T`, from a ring map of the hull at that time (`grown_exists` at a given time). -/
theorem grown_at (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (A : Curve) (hA : IGBlueprint.QGrown.LineData I A)
    (hD : IGBlueprint.QGrown.Driven I A) (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) (s : ℝ) (hs : 0 < s) (f : ℂ → ℂ)
    (hf : RingMap (hullAt I A T) s f) : ∃ J, Grown I (A.part 0 T) s J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hD hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]

open IGBlueprint.QGrown in
/-- `grown_at` at a time up to the end of the line. -/
theorem grown_at_end (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (A : Curve) (hA : IGBlueprint.QGrown.LineData I A)
    (hD : IGBlueprint.QGrown.Driven I A) (T : ℝ) (hT : T ∈ Ioc (0 : ℝ) 1) (hα0 : 0 < (value (A.run T)).re) (s : ℝ) (hs : 0 < s) (f : ℂ → ℂ)
    (hf : RingMap (hullAt I A T) s f) (hHT : Hull (hullAt I A T)) : ∃ J, Grown I (A.part 0 T) s J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hH : Hull (hullAt I A T) := hHT
  obtain ⟨g, hg⟩ := IGBlueprint.QGrown.piece_ring_end I A T s f hI hA hT hH hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := IGBlueprint.QGrown.piece_stub_end I A T hI hA hD hT
  obtain ⟨e, he, h'⟩ := hray
  have hend0 : pt (e.η t') = I.map (pt (Complex.exp (value (A.run T) - I.modulus))) := by
    have h1 := congrArg Curve.finish h'
    rw [Lib.N27_1.PrefixState.finish_prefixTo he t', hfin, Lib.N31_6.finish_part] at h1
    exact h1.symm
  obtain ⟨d, htip, hread⟩ := IGBlueprint.QGrown.piece_driver_end I A T s t' (t' + 1) g Φ e hI hA hT hH hs hg hΦ he ht' h' (lt_add_one t') hα0 hend0
  obtain ⟨F, hF, harm⟩ := IGBlueprint.QGrown.piece_arms_end I A T s g Φ hI hsep hA hD hT hH hs hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := IGBlueprint.QGrown.piece_region_end I J A T hI hA hD hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs hqK hH.compact hH.sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.le]

theorem modulusAlongWhole (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ModulusAlongWhole I := by
  intro A hA hD
  have hm : 0 < I.modulus := hI.2.2.2.1
  set q : ℝ := IGBlueprint.QGrown.q I with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq, IGBlueprint.QGrown.q, Real.exp_lt_one_iff]; linarith
  set L : ℝ → ℂ := IGBlueprint.QGrown.lineProj I A with hL
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖L t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [hL, IGBlueprint.QGrown.lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn L (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (IGBlueprint.QGrown.continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : L 0 ∈ closedBall (0 : ℂ) q := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q
    simp [hq, IGBlueprint.QGrown.q]
  set K0 : Set ℂ := closedBall 0 q with hK0
  set K : ℝ → Set ℂ := fun t => IGBlueprint.QGrown.hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  -- the line at double speed, so that the hull facts also hold at the end of the line
  set γ : ℝ → ℂ := fun u => L (min (2 * u) 1) with hγ
  set K' : ℝ → Set ℂ := fun u => IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ γ '' Icc 0 u) with hK'
  have hpar : ∀ u ∈ Ico (0 : ℝ) 1, min (2 * u) 1 ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨le_min (by linarith [hu.1]) zero_le_one, min_le_right _ _⟩
  have hγc : ContinuousOn γ (Ico 0 1) :=
    hcont.comp (Continuous.continuousOn (by fun_prop)) hpar
  have hγm : MapsTo γ (Ico 0 1) (ball 0 1) := fun u hu => hball _ (hpar u hu)
  have hγ0 : γ 0 ∈ K0 := by
    have : γ 0 = L 0 := by simp [hγ]
    rw [this]
    exact h0
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 γ K' (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) hγc hγm hγ0 (fun t => rfl)
  have hKK : ∀ t ∈ Icc (0 : ℝ) 1, K' (t / 2) = K t := by
    intro t ht
    have : γ '' Icc 0 (t / 2) = L '' Icc 0 t := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨2 * u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        show L (2 * u) = L (min (2 * u) 1)
        rw [min_eq_left (by linarith [hu.2, ht.2])]
      · rintro ⟨v, hv, rfl⟩
        refine ⟨v / 2, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        show L (min (2 * (v / 2)) 1) = L v
        rw [mul_div_cancel₀ v two_ne_zero, min_eq_left (hv.2.trans ht.2)]
    show IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ γ '' Icc 0 (t / 2))
      = IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ L '' Icc 0 t)
    rw [this]
  have half : ∀ t ∈ Icc (0 : ℝ) 1, t / 2 ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hH : ∀ t ∈ Icc (0 : ℝ) 1, Hull (K t) := fun t ht => by
    rw [← hKK t ht]
    exact (hHull _ (half t ht)).1
  have hKm : MonotoneOn K (Icc 0 1) := fun a ha b hb hab => by
    rw [← hKK a ha, ← hKK b hb]
    exact hmono (half a ha) (half b hb) (by linarith)
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) 1 → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hH t ht)
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hanti : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → m b ≤ m a := fun a ha b hb hab =>
    modulus_le (hH a ha) (hmf a ha) (hmf b hb) (hKm ha hb hab)
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ L '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show IGBlueprint.Lib.RingGrowth.fill (ball 0 1) (K0 ∪ L '' Icc 0 0) = K0
      rw [this]
      exact IGBlueprint.QGrown.fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 h00
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact IGBlueprint.QGrown.ringMap_id hm
    exact le_antisymm (modulus_le (hH 0 h00) h2 h1 Subset.rfl) (modulus_le (hH 0 h00) h1 h2 Subset.rfl)
  have hmc : ContinuousOn m (Icc 0 1) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 1 ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht.2
        have hpk : ∀ V : Set ℂ, IsOpen V → IsPreconnected V → V ⊆ ball 0 1 → (V \ K t).Nonempty →
            (∀ s ∈ Ico 0 t, Disjoint V (K s)) → Disjoint V (K t) := by
          intro V hV hVc hVs hne hd
          rw [← hKK t ht] at hne ⊢
          refine hpocket (t / 2) ⟨by linarith, by linarith [ht.2]⟩ V hV hVc hVs hne fun s hs => ?_
          have h2s : 2 * s ∈ Ico 0 t := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have e := hKK (2 * s) ⟨h2s.1, h2s.2.le.trans ht.2⟩
          rw [mul_div_cancel_left₀ s two_ne_zero] at e
          rw [e]
          exact hd _ h2s
        have := goalLeft K 0 t h (fun u hu => hH u (hsub hu)) (hKm.mono hsub) hpk
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) 1 ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 1 ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ht.1
        have hrt : ∀ C : Set ℂ, IsCompact C → C ⊆ ball 0 1 \ K t → ∀ᶠ s in 𝓝[>] t, Disjoint C (K s) := by
          intro C hC hCs
          rw [← hKK t ht] at hCs
          have h1 := hright (t / 2) ⟨by linarith [ht.1], by linarith⟩ C hC hCs
          have htd : Tendsto (fun s : ℝ => s / 2) (𝓝[>] t) (𝓝[>] (t / 2)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s (hs : t < s) => ?_⟩
            · exact ((continuous_id.div_const (2 : ℝ)).tendsto t).mono_left nhdsWithin_le_nhds
            · show t / 2 < s / 2
              linarith
          have hlt : ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t 1 := Ioo_mem_nhdsGT h
          filter_upwards [htd.eventually h1, hlt] with s hs hs1
          rwa [hKK s ⟨ht.1.trans hs1.1.le, hs1.2.le⟩] at hs
        have := goalRight K t 1 h (fun u hu => hH u (hsub hu)) (hKm.mono hsub) hrt m f
          (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) 1 ∩ Ioi t = ∅ := by
          rw [h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.2) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hself : ContinuousWithinAt m {t} t := continuousWithinAt_singleton
    refine ((hleft.union hr).union hself).mono fun u hu => ?_
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Or.inl ⟨hu, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hI01 : ∀ v ∈ Ioo (0 : ℝ) 1, v ∈ Icc (0 : ℝ) 1 := fun v hv => Ioo_subset_Icc_self hv
  have hgrown : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) (m v) J := fun v hv =>
    grown_at I hI hsep A hA hD v hv (m v) (hmf v (hI01 v hv)).pos (f v) (hmf v (hI01 v hv))
  have hgrown1 : ∀ v ∈ Ioc (0 : ℝ) 1, ∃ J, Grown I (A.part 0 v) (m v) J := by
    intro v hv
    rcases hv.2.lt_or_eq with h | h
    · exact hgrown v ⟨hv.1, h⟩
    · subst h
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hα0 : 0 < (value (A.run 1)).re := by
        obtain ⟨w, hw, ew⟩ := hA.2.2.1
        have : value (A.run 1) = w := by
          show value A.finish = w
          rw [← ew]; rfl
        rw [this]; exact hw.1
      exact grown_at_end I hI hsep A hA hD 1 hv hα0 (m 1) (hmf 1 h1).pos (f 1) (hmf 1 h1) (hH 1 h1)
  have hfall : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, u < v → m v < m u := by
    intro u hu v hv huv
    obtain ⟨J, hJ⟩ := hgrown u hu
    obtain ⟨J', hJ'⟩ := hgrown v hv
    have := IGBlueprint.QGrow.modulus_falls I J J' A u v hI hA hD hu.1 huv hv.2 hJ.2.1 hJ'.2.1
      hJ.1 hJ'.1 hJ.2.2.2.2.2.1 hJ'.2.2.2.2.2.1
    rwa [hJ.2.2.1, hJ'.2.2.1] at this
  refine ⟨m, hmc, ?_, hm0, fun v hv s => ?_⟩
  · intro a ha b hb hab
    have hu : (2 * a + b) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hv : (a + 2 * b) / 3 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    calc m b ≤ m ((a + 2 * b) / 3) := hanti _ (hI01 _ hv) b hb (by linarith)
      _ < m ((2 * a + b) / 3) := hfall _ hu _ hv (by linarith)
      _ ≤ m a := hanti a ha _ (hI01 _ hu) (by linarith)
  · constructor
    · rintro ⟨J, hJ⟩
      obtain ⟨J', hJ'⟩ := hgrown1 v hv
      have := IGBlueprint.Root79Transport.same_modulus hJ'.2.1 hJ.2.1 (hJ'.1.trans hJ.1.symm)
        (hJ'.2.2.2.2.2.1.trans hJ.2.2.2.2.2.1.symm)
      rwa [hJ'.2.2.1, hJ.2.2.1] at this
    · rintro rfl
      exact hgrown1 v hv

end IGBlueprint.CutRoute
end
end

namespace IGBlueprint.CutRoute
open IGBlueprint IGBlueprint.QLines
open Set

/-- PART 3 of the root. -/
theorem modulusAlong (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ModulusAlong I := by
  intro A hA hD
  obtain ⟨m, hc, ha, h0, h⟩ := modulusAlongWhole I hI hsep A hA hD
  exact ⟨m, hc, ha, h0, fun v hv s _ => h v (Ioo_subset_Ioc_self hv) s⟩

/-- The cut along a proper initial piece of the line has a larger modulus than the cut along the whole line. -/
theorem modulus_fall_to_end (I J J' : AnnularCut) (hI : I.marked) (hsep : I.separated) (A : Curve) (hA : LineData I A)
    (hD : Driven I A) (v s s' : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) (hJ : Grown I (A.part 0 v) s J) (hJ' : Grown I A s' J') :
    s' < s := by
  obtain ⟨m, -, ha, -, h⟩ := modulusAlongWhole I hI hsep A hA hD
  have h1 : m v = s := (h v (Ioo_subset_Ioc_self hv) s).1 ⟨J, hJ⟩
  have h2 : m 1 = s' := (h 1 ⟨one_pos, le_rfl⟩ s').1 ⟨J', by rwa [Lib.N1_1.part_zero_one]⟩
  rw [← h1, ← h2]
  exact ha (Ioo_subset_Icc_self hv) (right_mem_Icc.2 zero_le_one) hv.2

/-- `cutStop_of_ref` with PART 3 supplied. -/
theorem cutStop_of_ref_reach (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hL : RefLineS p)
    (hR : ∀ I : AnnularCut, I.marked → I.separated → ReachAll I) (hA : GrowthAnalytic) : CutStop p :=
  cutStop_of_ref p hp hO hL (fun I hI hs => modulusAlong I hI hs) hR hA

end IGBlueprint.CutRoute

end Part_CutStopModulus

section Part_CutStopReach
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! ### copied word for word from s4, `QLinesRoot.lean` (cef98db4dcf6; unchanged in d02d1c0fe705) -/

namespace IGBlueprint.QLines

end IGBlueprint.QLines

/-! ### new words -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines


end IGBlueprint.CutRoute

/-! ### Root of CutStop: the named parts and the proof of the theorem from them -/

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N23_1 (radialCoverTip)


section StripProof

open Real
open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3
open scoped Topology


end StripProof

/-! ### Arcs of an injective lifted line -/

end IGBlueprint.CutRoute


/-! ### The reference line (words of the reference coupling) -/

namespace IGBlueprint.QLines

open IGBlueprint

end IGBlueprint.QLines

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines Real
open scoped Topology

end IGBlueprint.CutRoute

/-! ### A cut is a standard Borel space -/

namespace IGBlueprint.CutRoute

open IGBlueprint

instance : StandardBorelSpace OuterObservation := outer_standard

end IGBlueprint.CutRoute

/-! ### The grown cut (PART 4) -/

section ReachProof
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.RingGrowth
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.QGrown
open IGBlueprint

section S2Facts

/-! Lifted as they stand from s2's green root (GrowthEdgeRootCheck.lean 855762f88931). A module cannot hold them
before the data of block Q is in the tree. -/

open Metric Complex IGBlueprint.Lib.N79_1RingEdge


end S2Facts


lemma modulus_reach (I : AnnularCut) (hm : 0 < I.modulus) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) :
    ∃ x < I.modulus, ∀ A : Curve, LineData I A → Driven I A → (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) →
      ∃ T ∈ Ioo (0 : ℝ) 1, ∃ f, RingMap (hullAt I A T) s f := by
  have hq0 : 0 < q I := Real.exp_pos _
  have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
  -- a radius beyond which the modulus is below `s`
  set δ : ℝ := min (1 / 4) (Real.exp (-(2 * π ^ 2 / s) - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  set x : ℝ := I.modulus + Real.log (1 - δ / 2) with hx
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hx0 : x < I.modulus := by
    have : Real.log (1 - δ / 2) < 0 := Real.log_neg (by linarith) (by linarith)
    rw [hx]; linarith
  refine ⟨x, hx0, fun A hA hD hreach => ?_⟩
  obtain ⟨t₀, ht₀, hxt⟩ := hreach
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : ℂ, A.run t = pt w ∧ w.re ∈ Ico 0 I.modulus := by
    intro t ht
    have h := hA.2.2.2 (mem_image_of_mem A.run ht)
    rcases h with ⟨w, hw, e⟩ | ⟨w, hw, e⟩
    · exact ⟨w, e.symm, hw.1.le, hw.2⟩
    · have : w.re = 0 := hw
      exact ⟨w, e.symm, this.symm.le, this ▸ hm⟩
  have hnorm : ∀ t, ‖lineProj I A t‖ = Real.exp ((value (A.run t)).re - I.modulus) := by
    intro t
    rw [lineProj, Complex.norm_exp]
    simp
  have hcont : ContinuousOn (lineProj I A) (Icc 0 1) := by
    have hv : ContinuousOn (fun t => value (A.run t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      obtain ⟨w, hw, -⟩ := hrun t ht
      have h1 : ContinuousAt value (A.run t) := by
        rw [hw, pt]
        refine OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_
        exact continuousAt_id
      exact (h1.comp (continuous_run A).continuousAt).continuousWithinAt
    exact Complex.continuous_exp.comp_continuousOn (hv.sub continuousOn_const)
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, lineProj I A t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, h⟩ := hrun t ht
    rw [mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff, hw]
    show w.re - I.modulus < 0
    linarith [h.2]
  have h0 : lineProj I A 0 ∈ closedBall (0 : ℂ) (q I) := by
    have : A.run 0 = pt (I.driver * Complex.I) := hA.2.1
    rw [mem_closedBall_zero_iff, hnorm, this]
    show Real.exp (((I.driver : ℂ) * Complex.I).re - I.modulus) ≤ q I
    simp [q]
  -- the time near the end
  have hend : ∃ t₁ ∈ Ioo (0 : ℝ) 1, 1 - δ < ‖lineProj I A t₁‖ := by
    have h1 : 1 - δ < ‖lineProj I A t₀‖ := by
      rw [hnorm]
      have : Real.log (1 - δ / 2) ≤ (value (A.run t₀)).re - I.modulus := by rw [hx] at hxt; linarith
      have := Real.exp_le_exp.2 this
      rw [Real.exp_log (by linarith)] at this
      linarith
    have hc : ContinuousOn (fun t => ‖lineProj I A t‖) (Icc 0 1) := hcont.norm
    have hmem : t₀ ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact ht₀
    have hne : (𝓝[Ioo (0 : ℝ) 1] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have htd : Tendsto (fun t => ‖lineProj I A t‖) (𝓝[Ioo (0 : ℝ) 1] t₀) (𝓝 ‖lineProj I A t₀‖) :=
      (hc t₀ ht₀).mono Ioo_subset_Icc_self
    obtain ⟨t₁, h2, h3⟩ := ((htd.eventually_const_lt h1).and self_mem_nhdsWithin).exists
    exact ⟨t₁, h3, h2⟩
  obtain ⟨t₁, ht₁, hbig⟩ := hend
  -- the hulls
  set K0 : Set ℂ := closedBall 0 (q I) with hK0
  set K : ℝ → Set ℂ := fun t => hullAt I A t with hKdef
  have hK0c : IsConnected K0 := (convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self hq0.le⟩
  have hK0n : K0.Nontrivial := by
    refine ⟨0, mem_closedBall_self hq0.le, (q I : ℂ), ?_, ?_⟩
    · rw [hK0, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    · exact_mod_cast hq0.ne
  obtain ⟨hHull, hmono, hpocket, hright⟩ := goalFill K0 (lineProj I A) K (isCompact_closedBall _ _) hK0c hK0n
    (closedBall_subset_ball hq1) (mem_closedBall_self hq0.le) (hcont.mono Ico_subset_Icc_self)
    (fun t ht => hball t (Ico_subset_Icc_self ht)) h0 (fun t => rfl)
  have hsubI : Icc (0 : ℝ) t₁ ⊆ Ico 0 1 := fun t ht => ⟨ht.1, ht.2.trans_lt ht₁.2⟩
  have hex : ∀ t, ∃ m f, t ∈ Icc (0 : ℝ) t₁ → RingMap (K t) m f := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) t₁
    · obtain ⟨m, f, h⟩ := goalMap (K t) (hHull t (hsubI ht)).1
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose m f hmf using hex
  have hm0 : m 0 = I.modulus := by
    have hK00 : K 0 = K0 := by
      have : K0 ∪ lineProj I A '' Icc (0 : ℝ) 0 = K0 := by
        rw [Icc_self, image_singleton, union_singleton, insert_eq_of_mem h0]
      show Lib.RingGrowth.fill (ball 0 1) (K0 ∪ lineProj I A '' Icc 0 0) = K0
      rw [this]
      exact fill_disc hq0 hq1
    have h1 : RingMap (K 0) (m 0) (f 0) := hmf 0 ⟨le_rfl, ht₁.1.le⟩
    have h2 : RingMap (K 0) I.modulus id := by rw [hK00]; exact ringMap_id hm
    have hH : Hull (K 0) := (hHull 0 ⟨le_rfl, zero_lt_one⟩).1
    exact le_antisymm (modulus_le hH h2 h1 Subset.rfl) (modulus_le hH h1 h2 Subset.rfl)
  have hm1 : m t₁ < s := by
    have hmem : lineProj I A t₁ ∈ K t₁ := (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).2
    have h1 : RingMap (K t₁) (m t₁) (f t₁) := hmf t₁ ⟨ht₁.1.le, le_rfl⟩
    have hlt1 : ‖lineProj I A t₁‖ < 1 := mem_ball_zero_iff.1 (hball t₁ ⟨ht₁.1.le, ht₁.2.le⟩)
    have h2 := goalLength (K t₁) (m t₁) (f t₁) (hHull t₁ ⟨ht₁.1.le, ht₁.2⟩).1 h1 _ hmem (by linarith)
    have h3 : 2 * π ^ 2 / s < Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) := by
      have h4 : 2 * (1 - ‖lineProj I A t₁‖) < Real.exp (-(2 * π ^ 2 / s)) := by
        have h5 : δ ≤ Real.exp (-(2 * π ^ 2 / s) - 1) / 2 := min_le_right _ _
        have h6 : Real.exp (-(2 * π ^ 2 / s) - 1) < Real.exp (-(2 * π ^ 2 / s)) := Real.exp_lt_exp.2 (by linarith)
        linarith
      have h7 : 0 < 2 * (1 - ‖lineProj I A t₁‖) := by linarith
      have h8 := Real.log_lt_log h7 h4
      rw [Real.log_exp] at h8
      rw [one_div, Real.log_inv]
      linarith
    have h9 : 0 < 2 * π ^ 2 / s := div_pos (by positivity) hs.1
    by_contra hcon
    have h10 : s * (2 * π ^ 2 / s) < m t₁ * Real.log (1 / (2 * (1 - ‖lineProj I A t₁‖))) :=
      mul_lt_mul' (not_lt.1 hcon) h3 h9.le h1.pos
    rw [mul_div_cancel₀ _ hs.1.ne'] at h10
    linarith
  have hmc : ContinuousOn m (Icc 0 t₁) := by
    intro t ht
    have hleft : ContinuousWithinAt m (Icc 0 t₁ ∩ Iio t) t := by
      rcases ht.1.lt_or_eq with h | h
      · have hsub : Icc 0 t ⊆ Icc 0 t₁ := Icc_subset_Icc_right ht.2
        have := goalLeft K 0 t h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI))
          (fun V hV hVc hVs hne hd => hpocket t ⟨h, ht.2.trans_lt ht₁.2⟩ V hV hVc hVs hne hd)
          m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Iio t = ∅ := by
          rw [← h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.1) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hr : ContinuousWithinAt m (Icc 0 t₁ ∩ Ioi t) t := by
      rcases ht.2.lt_or_eq with h | h
      · have hsub : Icc t t₁ ⊆ Icc 0 t₁ := Icc_subset_Icc_left ht.1
        have := goalRight K t t₁ h (fun u hu => (hHull u (hsubI (hsub hu))).1)
          (hmono.mono (hsub.trans hsubI)) (hright t (hsubI ht)) m f (fun u hu => hmf u (hsub hu))
        exact this.mono_left (nhdsWithin_mono _ inter_subset_right)
      · have : Icc (0 : ℝ) t₁ ∩ Ioi t = ∅ := by
          rw [h]
          exact eq_empty_iff_forall_notMem.2 fun u hu => (not_lt.2 hu.1.2) hu.2
        rw [this]
        simp [ContinuousWithinAt]
    have hself : ContinuousWithinAt m {t} t := continuousWithinAt_singleton
    refine ((hleft.union hr).union hself).mono fun u hu => ?_
    rcases lt_trichotomy u t with h | h | h
    · exact Or.inl (Or.inl ⟨hu, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hu, h⟩)
  have hiv : s ∈ Ioo (m t₁) (m 0) := ⟨hm1, by rw [hm0]; exact hs.2⟩
  obtain ⟨T, hT, hTs⟩ := intermediate_value_Ioo' ht₁.1.le hmc hiv
  refine ⟨T, ⟨hT.1, hT.2.trans ht₁.2⟩, f T, ?_⟩
  have := hmf T ⟨hT.1.le, hT.2.le⟩
  rwa [hTs] at this

/-! ### one line -/

theorem reach_grown (I : AnnularCut) (hI : I.marked) (hsep : I.separated) (s : ℝ) (hs : s ∈ Ioo 0 I.modulus) :
    ∃ x ∈ Ioo 0 I.modulus, ∀ A : Curve, LineData I A → Driven I A →
      (∃ t ∈ unitInterval, x ≤ (value (A.run t)).re) → ∃ T ∈ Ioo (0 : ℝ) 1, ∃ J : AnnularCut,
        J.outer = I.outer ∧ J.marked ∧ J.modulus = s ∧ J.time > I.time ∧ I.stub.StrictPrefix J.stub ∧
          J.stub = I.stub.join ((A.part 0 T).map (I.logPoint ∘ value)) ∧ I.grownAlong (A.part 0 T) J := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨x0, hx0, H⟩ := modulus_reach I hm s hs
  refine ⟨max x0 (I.modulus / 2), ⟨lt_of_lt_of_le (half_pos hm) (le_max_right _ _),
    max_lt hx0 (half_lt_self hm)⟩, fun A hA hD hreach => ?_⟩
  obtain ⟨t, ht, hxt⟩ := hreach
  obtain ⟨T, hT, f, hf⟩ := H A hA hD ⟨t, ht, (le_max_left _ _).trans hxt⟩
  obtain ⟨g, hg⟩ := piece_ring I A T s f hI hA hT hf
  have hq0 : 0 < q I := Real.exp_pos _
  have hqK : closedBall 0 (q I) ⊆ hullAt I A T := by
    intro z hz
    have hq1 : q I < 1 := by rw [q, Real.exp_lt_one_iff]; linarith
    exact ⟨closedBall_subset_ball hq1 hz, fun h => h.1.2 (Or.inl hz)⟩
  obtain ⟨Φ, hΦ⟩ := piece_lift I _ s g hm hs.1 hqK hg
  obtain ⟨t', ht', hray, hpre, hfin⟩ := piece_stub I A T hI hA hD hT
  obtain ⟨e, he, h', t'', ht'', h''⟩ := hray
  obtain ⟨d, htip, hread⟩ := piece_driver I A T s t' t'' g Φ e hI hA hT hs.1 hg hΦ he ht' h' ht'' h''
  obtain ⟨F, hF, harm⟩ := piece_arms I A T s g Φ hI hsep hA hD hT hs.1 hg hΦ e t' d he h' htip hread
  set J : AnnularCut := ⟨I.outer, stubAfter I (A.part 0 T), t', s, d, F⟩ with hJ
  obtain ⟨hfill, hcpt, hreg⟩ := piece_region I J A T hI hA hD hT rfl rfl
  obtain ⟨hext, hval, hpole⟩ := piece_map I J _ g hI rfl hs.1 hqK (hull_at I A T hI hA hT).compact (hull_at I A T hI hA hT).sub hg hreg
  have hes : 0 < Real.exp (-s) := Real.exp_pos _
  have hes1 : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith [hs.1]
  -- the new logarithmic point is the old one after `Φ`
  have hlog : ∀ w ∈ cStrip s, J.logPoint w = I.logPoint (Φ w) := by
    intro w hw
    have hmem : Complex.exp (w - (s : ℂ)) ∈ cAnn (Real.exp (-s)) := by
      have h1 : w.re ∈ Icc 0 s := hw
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        simp; linarith [h1.1]
      · rw [Complex.norm_exp, Real.exp_le_one_iff]
        simp; linarith [h1.2]
    show J.map (pt (Complex.exp (w - (s : ℂ)))) = I.map (pt (Complex.exp (Φ w - (I.modulus : ℂ))))
    rw [hΦ.eq w hw]
    exact hval _ hmem
  have hopen : J.openStrip ⊆ cStrip s := fun w (hw : w.re ∈ Ioo 0 s) => ⟨hw.1.le, hw.2.le⟩
  have hd : (d : ℂ) * Complex.I ∈ cStrip s := by
    show ((d : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  have hsS : (s : ℂ) ∈ cStrip s := by
    show (s : ℂ).re ∈ Icc 0 s
    simp [hs.1.le]
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => hΦ.strip w hw
  have hlim : ∀ z ∈ cStrip s, Tendsto Φ (𝓝[J.openStrip] z) (𝓝 (Φ z)) := fun z hz =>
    (hΦ.cont z hz).mono hopen
  have hlimI : Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
    rw [← hΦ.out]
    exact hlim _ hsS
  have hfits : J.fits := by
    have hIf : I.fits := hI.2.2.2.2.2.2.2.2
    have hdl : ∀ w ∈ J.openStrip, J.diskLog w = I.diskLog (Φ w) := by
      intro w hw
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) = _
      rw [hlog w (hopen hw)]
      rfl
    have hev : ∀ z : ℂ, J.diskLog =ᶠ[𝓝[J.openStrip] z] (I.diskLog ∘ Φ) :=
      fun z => eventually_nhdsWithin_of_forall hdl
    refine ⟨(hIf.1.comp hlimI).congr' (hev _).symm, hpole, fun y hy => ?_⟩
    obtain ⟨y', hy', e⟩ := hΦ.edge y hy
    obtain ⟨a, ha, hta⟩ := hIf.2.2 y' hy'
    refine ⟨a, ha, ?_⟩
    have hmemS : (s : ℂ) + y * Complex.I ∈ cStrip s := by
      show ((s : ℂ) + y * Complex.I).re ∈ Icc 0 s
      simp [hs.1.le]
    have h1 : Tendsto Φ (𝓝[J.openStrip] ((s : ℂ) + y * Complex.I))
        (𝓝[I.openStrip] ((I.modulus : ℂ) + y' * Complex.I)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => hmaps hw⟩
      rw [← e]
      exact hlim _ hmemS
    exact (hta.comp h1).congr' (hev _).symm
  have hJm : J.marked := by
    have hreads : J.readsTip e := by
      refine hread.congr' (eventually_nhdsWithin_of_forall fun w (hw : w ∈ J.openStrip) => ?_)
      show value (e.j t' (I.logPoint (Φ w))) = value (e.j t' (J.logPoint w))
      rw [hlog w (hopen hw)]
    refine ⟨hI.1, hfill, hcpt, hs.1, hext, ?_, hF, ⟨e, he, h', hreads⟩, hfits⟩
    show J.logPoint ((d : ℂ) * Complex.I) = (stubAfter I (A.part 0 T)).finish
    rw [hlog _ hd, htip, hfin]
  refine ⟨T, hT, J, rfl, hJm, rfl, ht', hpre, rfl, Φ, hΦ.cont.mono hopen, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun w hw => ⟨hmaps hw, (hlog w (hopen hw)).symm⟩
  · show Tendsto Φ (𝓝[J.openStrip] (s : ℂ)) (𝓝 (I.modulus : ℂ))
    rw [← hΦ.out]
    exact hlim _ hsS
  · show Tendsto Φ (𝓝[J.openStrip] ((d : ℂ) * Complex.I)) (𝓝 (value (A.part 0 T).finish))
    rw [← htip]
    exact hlim _ hd
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.1 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]
  · intro y hy
    obtain ⟨z, hz, e⟩ := harm.2 y hy
    refine ⟨z, hz, ?_⟩
    rw [← e]
    refine hlim _ ?_
    show ((y : ℂ) * Complex.I).re ∈ Icc 0 s
    simp [hs.1.le]

end IGBlueprint.QGrown
end
end ReachProof

namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

/-- PART 4 -/
theorem reachAll_marked (I : AnnularCut) (hI : I.marked) (hsep : I.separated) : ReachAll I := by
  intro s hs
  obtain ⟨x, hx, H⟩ := IGBlueprint.QGrown.reach_grown I hI hsep s hs
  refine ⟨x, hx, fun A hA hD hreach => ?_⟩
  obtain ⟨T, hT, J, hJ⟩ := H A hA hD hreach
  exact ⟨T, hT, J, hJ⟩

theorem cutStop_of_modulus (p : PairParameters) (hp : p.good) (hO : RefOrdered p) (hL : RefLineS p)
    (hM : ∀ I : AnnularCut, I.marked → I.separated → ModulusAlong I)
    (hA : GrowthAnalytic) : CutStop p :=
  cutStop_of_ref p hp hO hL hM (fun I hI hs => reachAll_marked I hI hs) hA

end IGBlueprint.CutRoute
namespace IGBlueprint.CutRoute

open IGBlueprint IGBlueprint.QLines

end IGBlueprint.CutRoute

end
end Part_CutStopReach

section Part_P31_rayAnalytic
section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.PieceRay
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
attribute [-instance] IGBlueprint.curveTopology

def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)

/-- The radial driver generates a continuous trace. -/
def DrvGen (W : Angle) : Prop := Continuous (radialTip W) ∧ ∀ t : ℝ≥0, diskGenerated W t

/-- The ray read from a driver of the plane, with no gap. -/
noncomputable def rayOf (U : ℝ → ℝ) : PlaneRay := ⟨U, fun _ => 0, exteriorTipM U⟩

/-- Part A: the generating radial drivers are a Borel condition on the driver and one more path. -/
def DriverBorel : Prop :=
  ∃ M : Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)), MeasurableSet M ∧
    (∀ (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ)), (w, γ) ∈ M → DrvGen w) ∧
    ∀ w : C(ℝ≥0, ℝ), DrvGen w → ∃ γ : C(ℝ≥0, ℂ), (w, γ) ∈ M

/-- Part B: a generating radial driver has a chordal trace in every small window. -/
def TracedFromGen : Prop :=
  ∀ (W : Angle) (T : ℝ), Continuous W → 0 < T → T ≤ π / 16 →
    (∀ r ∈ Icc (0 : ℝ) T, |W r.toNNReal - W 0| < π / 8) → DrvGen W → TracedShortWindow W T

/-- Part C: on a cut with its conformal maps, the two clauses with the ray are Borel. -/
def CutBorel : Prop :=
  ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
    (R : Set ((AnnularCut × C(ℝ, ℝ)) × Z)), MeasurableSet R ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ∀ U : C(ℝ, ℝ), exteriorGenerated U →
        ((I.stub = (rayOf U).prefixTo I.time ∧ I.readsTip (rayOf U)) ↔ ∃ z, ((I, U), z) ∈ R)

/-- The radial driver of the exterior from a rational time. -/
def drvFrom (q : ℚ) (U : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  -(U.comp ⟨fun u : ℝ≥0 => (q : ℝ) + u, continuous_const.add NNReal.continuous_coe⟩)

theorem drvFrom_coe (q : ℚ) (U : C(ℝ, ℝ)) : ⇑(drvFrom q U) = exteriorDriver U q := rfl

theorem continuous_drvFrom (q : ℚ) : Continuous (drvFrom q) :=
  (ContinuousMap.continuous_precomp _).neg

theorem readsTip_congr (I : AnnularCut) {e e' : PlaneRay} (hU : e.U = e'.U) (hη : e.η = e'.η) :
    I.readsTip e ↔ I.readsTip e' := by
  cases e
  cases e'
  subst hU hη
  rfl

theorem prefixTo_congr {e e' : PlaneRay} (hη : e.η = e'.η) (s : ℝ) : e.prefixTo s = e'.prefixTo s := by
  cases e
  cases e'
  subst hη
  rfl

theorem rayAnalytic_of_parts (hA : DriverBorel) (hB : TracedFromGen) (hC : CutBorel) : RayAnalytic := by
  obtain ⟨M, hM, hMgen, hMex⟩ := hA
  obtain ⟨Z, mZ, sZ, R, hR, hRiff⟩ := hC
  refine ⟨C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z, inferInstance, inferInstance,
    {p | (∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M) ∧ ((p.1, p.2.1), p.2.2.2) ∈ R}, ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · have hq : ∀ q : ℚ, Measurable fun p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) =>
          (drvFrom q p.2.1, p.2.2.1 q) := fun q =>
        ((continuous_drvFrom q).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_apply q).comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      change MeasurableSet {p : AnnularCut × (C(ℝ, ℝ) × (ℚ → C(ℝ≥0, ℂ)) × Z) |
        ∀ q : ℚ, (drvFrom q p.2.1, p.2.2.1 q) ∈ M}
      rw [setOf_forall]
      exact MeasurableSet.iInter fun q => hq q hM
    · exact (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) hR)
  · intro I hg hfs hfc hm hext htip hforce hfits
    have key := hRiff I hg hfs hfc hm hext htip hforce hfits
    constructor
    · rintro ⟨e, hgen, hstub, hread⟩
      let U : C(ℝ, ℝ) := ⟨e.U, (N20_0.continuous_of_generated hgen).1⟩
      have hgU : exteriorGenerated U := exteriorGenerated_of_generated hgen
      have hη : e.η = (rayOf U).η := (exteriorTipM_eq_generated hgen).symm
      have hstub' : I.stub = (rayOf U).prefixTo I.time := hstub.trans (prefixTo_congr hη _)
      have hread' : I.readsTip (rayOf U) := (readsTip_congr I (e := e) (e' := rayOf U) rfl hη).1 hread
      obtain ⟨z, hz⟩ := (key U hgU).1 ⟨hstub', hread'⟩
      have hq : ∀ q : ℚ, ∃ γ : C(ℝ≥0, ℂ), (drvFrom q U, γ) ∈ M := fun q =>
        hMex _ (by rw [drvFrom_coe]; exact hgU q)
      choose γ hγ using hq
      exact ⟨(U, γ, z), hγ, hz⟩
    · rintro ⟨⟨U, γ, z⟩, hγ, hz⟩
      have hgU : exteriorGenerated U := by
        refine exteriorGenerated_of_rational_short_windows U.continuous fun q T hT0 hTπ hclose => ?_
        have hgen : DrvGen (exteriorDriver U q) := drvFrom_coe q U ▸ hMgen _ _ (hγ q)
        exact hB _ _ (drvFrom_coe q U ▸ (drvFrom q U).continuous) (by exact_mod_cast hT0) hTπ hclose hgen
      have hray : (rayOf U).generated :=
        generated_of_exteriorGenerated U.continuous hgU fun _ => ⟨le_rfl, by positivity⟩
      have h := (key U hgU).2 ⟨z, hz⟩
      exact ⟨rayOf U, hray, h⟩

end IGBlueprint.PieceRay
end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.HydroTrack IGBlueprint.Lib.SphereRiemann
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

theorem contDrv (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) :
    ContinuousOn (fun r : ℝ => w r.toNNReal) (Icc 0 (t : ℝ)) :=
  (w.continuous.comp continuous_real_toNNReal).continuousOn

/-- Projection along a σ-compact factor of the difference of two open sets is Borel. -/
theorem meas_fst_diff {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have hcl : IsClosed (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) :=
    ((hFc n).inter hB.isClosed_compl).preimage (continuous_id.prodMap continuous_subtype_val)
  have himg : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' (Prod.map id Subtype.val ⁻¹' (F n ∩ Bᶜ) : Set (X × compactCovering Y k)) := by
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -, hk⟩, rfl⟩
      exact ⟨(p.1, ⟨p.2, hk⟩), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, p.2.1), ⟨hp, trivial, p.2.2⟩, rfl⟩
  rw [himg]
  exact isClosedMap_fst_of_compactSpace _ hcl

theorem near_of_uniform (w : C(ℝ≥0, ℝ)) (q : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ s ∈ Icc (0 : ℝ) q, |w' s.toNNReal - w s.toNNReal| ≤ ε := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
    (tendsto_id (x := 𝓝 w))) (Icc 0 q) isCompact_Icc
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with w' hw' s hs
  have := hw' s.toNNReal ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩
  rw [Real.dist_eq, abs_sub_comm] at this
  exact this.le

/-- The growth constant of the flow on the disk of radius `ρ`. -/
noncomputable def flowK (ρ : ℝ) : ℝ := 2 / ((1 - ρ) * (1 - ρ))

theorem gron_mono {K ε x y : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (hxy : x ≤ y) :
    gronwallBound 0 K ε x ≤ gronwallBound 0 K ε y := by
  rw [gronwallBound_of_K_ne_0 hK.ne']
  simp only [zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hxy hK.le)) 1)
    (div_nonneg hε hK.le)

/-- The inverse radial map depends on the driver uniformly in the time and the point. -/
theorem inv_near (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ w' : C(ℝ≥0, ℝ) in 𝓝 w, ∀ t ≤ T, ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w' t x - radialInv w t x‖ < η := by
  set L : ℝ := flowK ρ with hL
  have hL0 : 0 ≤ L := div_nonneg zero_le_two (mul_self_nonneg _)
  set K : ℝ := ((Real.toNNReal (1 + L) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 < K := by
    rw [hK, Real.coe_toNNReal _ (by linarith)]; linarith
  have hc : Continuous fun ε : ℝ => gronwallBound 0 K (L * ε) T := by
    have : (fun ε : ℝ => gronwallBound 0 K (L * ε) T) =
        fun ε : ℝ => L * ε / K * (Real.exp (K * T) - 1) := by
      funext ε
      rw [gronwallBound_of_K_ne_0 hK0.ne']
      simp
    rw [this]
    fun_prop
  have h0 : gronwallBound 0 K (L * 0) T = 0 := by
    rw [gronwallBound_of_K_ne_0 hK0.ne']; simp
  have : ∀ᶠ ε : ℝ in 𝓝[>] 0, gronwallBound 0 K (L * ε) T < η :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by rw [h0]; exact hη))
  obtain ⟨ε, hε, hε0⟩ := (this.and self_mem_nhdsWithin).exists
  filter_upwards [near_of_uniform w T (mem_Ioi.1 hε0)] with w' hw' t ht x hx
  have h := N20_1T.radialInv_stable (W₁ := w') (W₂ := w) (T := t) (contDrv w' t) (contDrv w t)
    hρ hx hx (ε := ε) (fun s hs => hw' s ⟨hs.1, hs.2.trans (by exact_mod_cast ht)⟩)
  rw [sub_self, norm_zero] at h
  exact lt_of_le_of_lt (h.trans (gron_mono hK0 (mul_nonneg hL0 (le_of_lt hε0))
    (by exact_mod_cast ht))) hε

theorem inv_step {W : Angle} (hW : Continuous W) (r : ℝ≥0) {ρ : ℝ} (hρ : ρ < 1) {x : ℂ}
    (hx : ‖x‖ ≤ ρ) :
    ‖radialInv W r x - x‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) * r ∧ ‖radialInv W r x‖ ≤ ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans hx
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (RadSew.contW hW r) hxD
  have hur : u r = x := by rw [← radialMap_eq hu, hmap]
  have hsol : SolOn W 0 r u := fun a ha => ⟨hu.2.1 ha, hu.2.2 a ha⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) r := ⟨le_rfl, r.coe_nonneg⟩
  have hr : (r : ℝ) ∈ Icc (0 : ℝ) r := ⟨r.coe_nonneg, le_rfl⟩
  have hn : ∀ a ∈ Icc (0 : ℝ) r, ‖u a‖ ≤ ρ := fun a ha => by
    have := hsol.norm_mono ha hr ha.2
    simp only [hur] at this
    exact this.trans hx
  refine ⟨?_, hu.1 ▸ hn 0 h0⟩
  have hb : ∀ a ∈ Icc (0 : ℝ) r, ‖radField W a (u a)‖ ≤ ρ * ((1 + ρ) / (1 - ρ)) := by
    intro a ha
    set ξ := u a * cis (-W a.toNNReal) with hξ
    have hξn : ‖ξ‖ ≤ ρ := by
      rw [hξ, norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hn a ha
    have hq : ‖radQ ξ‖ ≤ (1 + ρ) / (1 - ρ) := by
      rw [radQ, norm_div]
      have h1 : ‖1 + ξ‖ ≤ 1 + ρ := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h2 : 1 - ρ ≤ ‖1 - ξ‖ := by
        have := norm_sub_norm_le (1 : ℂ) ξ
        rw [norm_one] at this
        linarith
      exact div_le_div₀ (by linarith) h1 (by linarith) h2
    rw [radField, norm_mul]
    exact mul_le_mul (hn a ha) hq (norm_nonneg _) hρ0
  have h := (convex_Icc (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hsol a ha).2) hb h0 hr
  rw [hur, hu.1, sub_zero, Real.norm_of_nonneg r.coe_nonneg] at h
  rwa [norm_sub_rev]

theorem inv_time (w : C(ℝ≥0, ℝ)) (T : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t x - radialInv w s x‖ ≤ L * ((t : ℝ) - s) := by
  set K : ℝ := ((Real.toNNReal (1 + flowK ρ) : ℝ≥0) : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hQ : 0 ≤ ρ * ((1 + ρ) / (1 - ρ)) :=
    mul_nonneg hρ0 (div_nonneg (by linarith) (by linarith))
  refine ⟨ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T), mul_nonneg hQ (Real.exp_pos _).le, ?_⟩
  intro s t hst htT x hx
  obtain ⟨r, rfl⟩ : ∃ r, t = s + r := ⟨t - s, (add_tsub_cancel_of_le hst).symm⟩
  have hxD : x ∈ D := mem_ball_zero_iff.2 (lt_of_le_of_lt hx hρ)
  obtain ⟨h1, h2⟩ := inv_step (RadSew.continuous_shiftW w.continuous s) r hρ hx
  rw [RadSew.radialInv_add w.continuous hxD]
  set y := radialInv (RadSew.shiftW w s) r x
  have h := N20_1T.radialInv_stable (W₁ := w) (W₂ := w) (T := s) (contDrv w s) (contDrv w s)
    hρ h2 hx (ε := 0) (fun a _ => by simp)
  rw [mul_zero, gronwallBound_ε0] at h
  have hsT : (s : ℝ) ≤ T := by exact_mod_cast le_trans hst htT
  have he : Real.exp (K * s) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsT hK0)
  calc ‖radialInv w s y - radialInv w s x‖ ≤ ‖y - x‖ * Real.exp (K * s) := h
    _ ≤ (ρ * ((1 + ρ) / (1 - ρ)) * r) * Real.exp (K * T) :=
        mul_le_mul h1 he (Real.exp_pos _).le (mul_nonneg hQ r.coe_nonneg)
    _ = ρ * ((1 + ρ) / (1 - ρ)) * Real.exp (K * T) * (((s + r : ℝ≥0) : ℝ) - s) := by
        push_cast; ring

/-- The inverse radial map depends on driver and time jointly, uniformly in the point. -/
theorem inv_near2 (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ p : C(ℝ≥0, ℝ) × ℝ≥0 in 𝓝 (w, t), ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv p.1 p.2 x - radialInv w t x‖ < η := by
  obtain ⟨L, hL, hlip⟩ := inv_time w (t + 1) hρ0 hρ
  have h1 := inv_near w (t + 1) hρ (η := η / 2) (half_pos hη)
  have h2 : ∀ᶠ t' : ℝ≥0 in 𝓝 t, t' ≤ t + 1 ∧ ∀ x : ℂ, ‖x‖ ≤ ρ →
      ‖radialInv w t' x - radialInv w t x‖ < η / 2 := by
    have hL1 : 0 < L + 1 := by linarith
    refine Metric.eventually_nhds_iff.2 ⟨min 1 (η / 2 / (L + 1)),
      lt_min one_pos (div_pos (half_pos hη) hL1), fun t' ht' => ?_⟩
    rw [NNReal.dist_eq, lt_min_iff] at ht'
    have ht1 : t' ≤ t + 1 := by
      have := (abs_lt.1 ht'.1).2
      exact_mod_cast (show (t' : ℝ) ≤ t + 1 by linarith)
    refine ⟨ht1, fun x hx => ?_⟩
    have hsmall : L * |(t' : ℝ) - t| < η / 2 := by
      have := (lt_div_iff₀ hL1).1 ht'.2
      nlinarith [abs_nonneg ((t' : ℝ) - t)]
    refine lt_of_le_of_lt ?_ hsmall
    rcases le_total t t' with h | h
    · have := hlip t t' h ht1 x hx
      rwa [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
    · have := hlip t' t h le_self_add x hx
      rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h))]
      exact this
  filter_upwards [prod_mem_nhds h1 h2] with ⟨w', t'⟩ ⟨a, b⟩ x hx
  have c := a t' b.1 x hx
  have d := b.2 x hx
  have := norm_sub_le_norm_sub_add_norm_sub (radialInv w' t' x) (radialInv w t' x)
    (radialInv w t x)
  change ‖radialInv w' t' x - radialInv w t x‖ < η
  linarith

theorem cont_inv {x : ℂ} (hx : x ∈ D) :
    Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 => radialInv p.1 p.2 x := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, t⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro η hη
  filter_upwards [inv_near2 w t (norm_nonneg x) (mem_ball_zero_iff.1 hx) hη] with p hp
  rw [dist_eq_norm]
  exact hp x le_rfl

theorem isOpen_dom :
    IsOpen {p : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ | p.2 ∈ radialDomain p.1.1 p.1.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨w, q⟩, z⟩ (hz : z ∈ radialDomain w q)
  have hbij := RadGen.bijOn_radialInv (contDrv w q)
  have hdom : ∀ (w' : C(ℝ≥0, ℝ)) (q' : ℝ≥0), radialInv w' q' '' D = radialDomain w' q' :=
    fun w' q' => (RadGen.bijOn_radialInv (contDrv w' q')).image_eq
  rw [← hdom w q] at hz
  obtain ⟨x₀, hx₀, rfl⟩ := hz
  have hx₀' : ‖x₀‖ < 1 := mem_ball_zero_iff.1 hx₀
  set r : ℝ := (1 - ‖x₀‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := ‖x₀‖ + r with hρ
  have hρ1 : ρ < 1 := by rw [hρ, hr]; linarith
  have hsub : closedBall x₀ r ⊆ closedBall 0 ρ := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  have hsubD : closedBall x₀ r ⊆ D := hsub.trans (closedBall_subset_ball hρ1)
  set f := radialInv w q with hf
  have hfd : DifferentiableOn ℂ f D := radialInv_differentiableOn (contDrv w q)
  have hfinj : InjOn f D := hbij.injOn
  have hsph : sphere x₀ r ⊆ D := sphere_subset_closedBall.trans hsubD
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr0.le)
    (((hfd.continuousOn.mono hsph).sub continuousOn_const).norm :
      ContinuousOn (fun x => ‖f x - f x₀‖) (sphere x₀ r))
  set ε := ‖f x₁ - f x₀‖ with hεdef
  have hε : 0 < ε := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hfinj (hsph hx₁) hx₀ h
    rw [this, mem_sphere, dist_self] at hx₁
    exact hr0.ne hx₁
  have hw' := inv_near2 w q (ρ := ρ) (by positivity) hρ1 (η := ε / 8) (by positivity)
  have hz' : ball (f x₀) (ε / 8) ∈ 𝓝 (f x₀) := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds hw' hz'] with ⟨⟨w', q'⟩, z'⟩ ⟨h1, h2⟩
  change z' ∈ radialDomain w' q'
  rw [← hdom w' q']
  set g := radialInv w' q' with hg
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn (contDrv w' q')
  have hnear : ∀ x ∈ closedBall x₀ r, ‖g x - f x‖ < ε / 8 := fun x hx =>
    h1 x (mem_closedBall_zero_iff.1 (hsub hx))
  have hdc : DiffContOnCl ℂ g (ball x₀ r) := by
    refine DifferentiableOn.diffContOnCl (hgd.mono ?_)
    rw [closure_ball x₀ hr0.ne']
    exact hsubD
  have hbd : ∀ x ∈ sphere x₀ r, 3 * ε / 4 ≤ ‖g x - g x₀‖ := by
    intro x hx
    have a := hnear x (sphere_subset_closedBall hx)
    have b := hnear x₀ (mem_closedBall_self hr0.le)
    have c : ε ≤ ‖f x - f x₀‖ := hmin hx
    have : f x - f x₀ = (g x - g x₀) - (g x - f x) + (g x₀ - f x₀) := by ring
    have d : ‖f x - f x₀‖ ≤ ‖g x - g x₀‖ + ‖g x - f x‖ + ‖g x₀ - f x₀‖ := by
      rw [this]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have hne : ∃ᶠ x in 𝓝 x₀, g x ≠ g x₀ := by
    have hinj := (RadGen.bijOn_radialInv (contDrv w' q')).injOn
    have : ∀ᶠ x in 𝓝[≠] x₀, g x ≠ g x₀ := by
      filter_upwards [nhdsWithin_le_nhds (RadGen.isOpen_D.mem_nhds hx₀), self_mem_nhdsWithin]
        with x hx hxne h
      exact hxne (hinj hx hx₀ h)
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  have hcover := hdc.ball_subset_image_closedBall hr0 hbd hne
  refine image_mono hsubD (hcover ?_)
  rw [mem_ball, dist_eq_norm]
  have b := hnear x₀ (mem_closedBall_self hr0.le)
  have c : ‖z' - f x₀‖ < ε / 8 := by rwa [mem_ball, dist_eq_norm] at h2
  have : z' - g x₀ = (z' - f x₀) - (g x₀ - f x₀) := by ring
  have d : ‖z' - g x₀‖ ≤ ‖z' - f x₀‖ + ‖g x₀ - f x₀‖ := this ▸ norm_sub_le _ _
  linarith

theorem isOpen_comp :
    IsOpen {p : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ |
      p.2 ∈ connectedComponentIn (D \ p.1.1 '' Icc 0 p.1.2) 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨⟨γ, q⟩, z⟩ (hz : z ∈ connectedComponentIn (D \ γ '' Icc 0 q) 0)
  have hTc : IsClosed (γ '' Icc 0 q) := (isCompact_Icc.image γ.continuous).isClosed
  set V := connectedComponentIn (D \ γ '' Icc 0 q) 0 with hV
  have hVo : IsOpen V := (RadGen.isOpen_D.sdiff hTc).connectedComponentIn
  have h0 : (0 : ℂ) ∈ D \ γ '' Icc 0 q := connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0
  have hVc : IsConnected V := ⟨⟨0, h0V⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hVo z hz
  have hj := (hVo.isConnected_iff_isPathConnected.1 hVc).joinedIn 0 h0V z hz
  set K := range hj.somePath ∪ closedBall z (r / 2) with hK
  have hKc : IsCompact K :=
    (isCompact_range hj.somePath.continuous).union (isCompact_closedBall _ _)
  have hKV : K ⊆ V := by
    refine union_subset (range_subset_iff.2 hj.somePath_mem) ?_
    exact (closedBall_subset_ball (by linarith)).trans hrV
  have hKpre : IsPreconnected K := by
    refine IsPreconnected.union z ?_ (mem_closedBall_self (by positivity))
      (isPreconnected_range hj.somePath.continuous) (convex_closedBall _ _).isPreconnected
    exact ⟨1, hj.somePath.target⟩
  have h0K : (0 : ℂ) ∈ K := Or.inl ⟨0, hj.somePath.source⟩
  have hdisj : Disjoint K (γ '' Icc 0 q) :=
    disjoint_left.2 fun x hx hx' => (connectedComponentIn_subset _ _ (hKV hx)).2 hx'
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings hKc hTc
  have hγ : ∀ᶠ γ' : C(ℝ≥0, ℂ) in 𝓝 γ, ∀ s ∈ Icc 0 (q + 1), dist (γ s) (γ' s) < δ / 2 := by
    have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1
      (tendsto_id (x := 𝓝 γ))) (Icc 0 (q + 1)) isCompact_Icc
    exact Metric.tendstoUniformlyOn_iff.1 h (δ / 2) (half_pos hδ)
  obtain ⟨τ, hτ, hτγ⟩ := Metric.continuousAt_iff.1 (γ.continuous.continuousAt (x := q))
    (δ / 2) (half_pos hδ)
  have hq' : ball q (min τ 1) ∈ 𝓝 q := ball_mem_nhds _ (lt_min hτ one_pos)
  have hz' : ball z (r / 2) ∈ 𝓝 z := ball_mem_nhds _ (by positivity)
  filter_upwards [prod_mem_nhds (prod_mem_nhds hγ hq') hz'] with ⟨⟨γ', q'⟩, z'⟩ ⟨⟨h1, h3⟩, h2⟩
  change z' ∈ connectedComponentIn (D \ γ' '' Icc 0 q') 0
  rw [mem_ball, lt_min_iff] at h3
  have hq1 : q' ≤ q + 1 := by
    have := h3.2
    rw [NNReal.dist_eq] at this
    have := (abs_lt.1 this).2
    exact_mod_cast (show (q' : ℝ) ≤ q + 1 by linarith)
  have hKsub : K ⊆ D \ γ' '' Icc 0 q' := by
    intro x hx
    refine ⟨(connectedComponentIn_subset _ _ (hKV hx)).1, ?_⟩
    rintro ⟨s, hs, rfl⟩
    refine disjoint_left.1 hsep (self_subset_thickening hδ K hx) ?_
    have hs1 := h1 s ⟨hs.1, hs.2.trans hq1⟩
    rcases le_total s q with hsq | hsq
    · exact mem_thickening_iff.2 ⟨γ s, mem_image_of_mem _ ⟨hs.1, hsq⟩,
        by rw [dist_comm]; linarith⟩
    · have hsτ : dist s q < τ := by
        refine lt_of_le_of_lt ?_ h3.1
        rw [NNReal.dist_eq, NNReal.dist_eq,
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hsq))]
        exact le_trans (sub_le_sub_right (NNReal.coe_le_coe.2 hs.2) _) (le_abs_self _)
      have hs2 := hτγ hsτ
      refine mem_thickening_iff.2 ⟨γ q, mem_image_of_mem _ ⟨bot_le, le_rfl⟩, ?_⟩
      have := dist_triangle (γ' s) (γ s) (γ q)
      rw [dist_comm (γ' s) (γ s)] at this
      linarith
  exact hKpre.subset_connectedComponentIn h0K hKsub (Or.inr (ball_subset_closedBall h2))

theorem exists_later (t : ℝ≥0) {P : ℝ≥0 → Prop} (h : ∀ᶠ s in 𝓝 t, P s) :
    ∃ q : ℚ, t < Real.toNNReal q ∧ P (Real.toNNReal q) := by
  have hc : Tendsto Real.toNNReal (𝓝 (t : ℝ)) (𝓝 t) := by
    have := continuous_real_toNNReal.tendsto (t : ℝ)
    rwa [Real.toNNReal_coe] at this
  obtain ⟨δ, hδ, hP⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h)
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + δ by linarith)
  refine ⟨q, Real.lt_toNNReal_iff_coe_lt.2 h1, hP ?_⟩
  rw [Real.dist_eq, abs_of_pos (by linarith)]
  linarith

theorem dom_eq (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (h : ∀ q : ℚ, ∀ z : ℂ, z ∈ radialDomain w (Real.toNNReal q) ↔
      z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0) (t : ℝ≥0) :
    radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 := by
  ext z
  constructor
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((w, s), z) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t (P := fun s => z ∈ radialDomain w s)
      ((isOpen_dom.preimage hc).mem_nhds hz)
    exact connectedComponentIn_mono 0 (sdiff_subset_sdiff_right
      (image_mono (Icc_subset_Icc_right hq.le))) ((h q z).1 hzq)
  · intro hz
    have hc : Continuous fun s : ℝ≥0 => (((γ, s), z) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    obtain ⟨q, hq, hzq⟩ := exists_later t
      (P := fun s => z ∈ connectedComponentIn (D \ γ '' Icc 0 s) 0)
      ((isOpen_comp.preimage hc).mem_nhds hz)
    have h2 := (h q z).2 hzq
    rw [← add_tsub_cancel_of_le hq.le] at h2
    exact (RadSew.mem_radialDomain_add_iff.1 h2).1

theorem drvGen_of (w : C(ℝ≥0, ℝ)) (γ : C(ℝ≥0, ℂ))
    (hU : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0)
    (hcl : ∀ t : ℝ≥0, ∀ n m : ℕ, ∃ x ∈ D, ‖x - cis (w t)‖ < 1 / (n + 1) ∧
      ‖radialInv w t x - γ t‖ < 1 / (m + 1)) : DrvGen w := by
  have hcis : ∀ a : ℝ, cis a ∈ sphere (0 : ℂ) 1 := fun a => by
    rw [mem_sphere_zero_iff_norm, cis, Complex.norm_exp_ofReal_mul_I]
  have h0 : γ 0 = cis (w 0) := by
    have hid : ∀ x ∈ D, radialInv w 0 x = x := fun x hx => by
      obtain ⟨⟨u, hu⟩, hmap⟩ := radialInv_spec (contDrv w 0) hx
      have h := radialMap_eq hu
      rw [hmap, NNReal.coe_zero, hu.1] at h
      exact h.symm
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl 0 n n
    rw [hid x hx] at h2
    rw [zero_add, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub (γ 0) x (cis (w 0))
    rw [norm_sub_rev (γ 0) x] at this
    linarith
  have htip : ∀ t : ℝ≥0, ContinuousOn (radialInv w t) (closure D) ∧ radialTip w t = γ t := by
    intro t
    have h0mem : (0 : ℂ) ∈ D \ γ '' Icc 0 t := connectedComponentIn_nonempty_iff.1
      ⟨0, hU t ▸ RadGen.zero_mem_radialDomain (contDrv w t)⟩
    have hR : radialDomain w t = connectedComponentIn (γ '' Icc 0 t ∪ sphere 0 1)ᶜ 0 := by
      rw [hU t]; exact connectedComponentIn_ball h0mem
    have h0C : (0 : ℂ) ∉ γ '' Icc 0 t ∪ sphere 0 1 := by
      rintro (h | h)
      · exact h0mem.2 h
      · simp at h
    have hTc := isCompact_track γ.continuous t
    have hCc : IsCompact (γ '' Icc 0 t ∪ sphere 0 1) := hTc.union (isCompact_sphere _ _)
    have hCconn : IsConnected (γ '' Icc 0 t ∪ sphere 0 1) := by
      refine IsConnected.union ⟨γ 0, mem_image_of_mem _ ⟨le_rfl, bot_le⟩, h0 ▸ hcis _⟩
        (isConnected_track γ.continuous t) (isConnected_sphere ?_ 0 zero_le_one)
      rw [Complex.rank_real_complex]
      exact_mod_cast one_lt_two
    have hlc : LocConn (γ '' Icc 0 t ∪ sphere (0 : ℂ) 1) :=
      locConn_union hTc.isClosed isClosed_sphere (locConn_track γ.continuous t)
        (@locConn_of_locallyConnectedSpace _ _ _ InteractingSLE.locallyConnectedSpace_sphere_one)
    obtain ⟨-, -, hfr⟩ := isLocallyConnected_frontier_of_peano hCc hCconn
      (locallyConnectedSpace_of_locConn hlc) h0C
    have hfr' : LocallyConnectedSpace (frontier (radialDomain w t)) := by rw [hR]; exact hfr
    have hbd : Bornology.IsBounded (radialDomain w t) := by
      refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
      rw [hU t]
      exact fun y hy => (connectedComponentIn_subset _ _ hy).1
    have hconf : SupercriticalConformalCovariance.IsConformalBijection (radialInv w t)
        (ball 0 1) (radialDomain w t) :=
      ⟨radialInv_differentiableOn (contDrv w t), RadGen.bijOn_radialInv (contDrv w t)⟩
    obtain ⟨heq, hcont, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball
      (RadGen.isOpen_radialDomain (contDrv w t)) hbd hfr' hconf
    set F := extendFrom (ball (0 : ℂ) 1) (radialInv w t) with hF
    have hEq : EqOn (radialInv w t) F (closedBall 0 1) := by
      intro v hv
      by_cases hvD : v ∈ D
      · exact (heq hvD).symm
      have : NeBot (𝓝[D] v) := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hv
      have hlim : Tendsto F (𝓝[D] v) (𝓝 (F v)) :=
        (hcont v hv).tendsto.mono_left (nhdsWithin_mono v ball_subset_closedBall)
      set g := fun y => Classical.epsilon fun z => z ∈ radialDomain w t ∧ radialMap w t z = y
        with hg
      have hval : radialInv w t v = limUnder (𝓝[D] v) g := by
        unfold radialInv; dsimp only; rw [if_neg hvD]
      rw [hval]
      refine Tendsto.limUnder_eq (hlim.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [heq hy]
      unfold radialInv; dsimp only; rw [if_pos hy]
    have hc : ContinuousOn (radialInv w t) (closure D) := by
      rw [D, closure_ball (0 : ℂ) one_ne_zero]; exact hcont.congr hEq
    refine ⟨hc, ?_⟩
    change radialInv w t (cis (w t)) = γ t
    refine dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
    rw [zero_add]
    have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
    obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) (ε / 2) (half_pos hε)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨x, hx, h1, h2⟩ := hcl t n m
    have h3 := hcd (subset_closure hx) (by rw [dist_eq_norm]; exact h1.trans hn)
    rw [dist_comm] at h3
    have h4 : dist (radialInv w t x) (γ t) < ε / 2 := by rw [dist_eq_norm]; exact h2.trans hm
    have := dist_triangle (radialInv w t (cis (w t))) (radialInv w t x) (γ t)
    linarith
  have hT : radialTip w = γ := funext fun t => (htip t).2
  refine ⟨hT ▸ γ.continuous, fun t => ?_⟩
  refine ⟨(htip t).1, radialInv_differentiableOn (contDrv w t),
    RadGen.bijOn_radialInv (contDrv w t), RadGen.invOn_radial (contDrv w t),
    RadGen.deriv_radialMap_zero (contDrv w t), ?_⟩
  rw [hT]
  exact hU t

attribute [local irreducible] radialInv radialDomain in
theorem driverBorel : DriverBorel := by
  set A : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ radialDomain p.1.1 (Real.toNNReal q)} with hA
  set B : ℚ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ) :=
    fun q => {p | p.2 ∈ connectedComponentIn (D \ p.1.2 '' Icc 0 (Real.toNNReal q)) 0} with hB
  set E : ℕ → ℕ → Set ((C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0) := fun n m =>
    {r | ∃ x ∈ D, ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1) ∧
      ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)} with hE
  have hAo : ∀ q, IsOpen (A q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.1, Real.toNNReal q), p.2) : (C(ℝ≥0, ℝ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_dom.preimage hc
  have hBo : ∀ q, IsOpen (B q) := fun q => by
    have hc : Continuous fun p : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℂ =>
        (((p.1.2, Real.toNNReal q), p.2) : (C(ℝ≥0, ℂ) × ℝ≥0) × ℂ) := by fun_prop
    exact isOpen_comp.preimage hc
  have hEo : ∀ n m, IsOpen (E n m) := fun n m => by
    have heq : E n m = ⋃ x ∈ D, ({r | ‖x - cis (r.1.1 r.2)‖ < 1 / (n + 1)} ∩
        {r | ‖radialInv r.1.1 r.2 x - r.1.2 r.2‖ < 1 / (m + 1)}) := by
      ext r
      simp only [hE, mem_setOf_eq, mem_iUnion, mem_inter_iff, exists_prop]
    rw [heq]
    refine isOpen_biUnion fun x hx => IsOpen.inter ?_ ?_
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.1 r.2 :=
        (continuous_fst.comp continuous_fst).eval continuous_snd
      have hc : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => cis (r.1.1 r.2) := by
        unfold cis; fun_prop
      exact isOpen_lt (continuous_const.sub hc).norm continuous_const
    · have hw : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 => r.1.2 r.2 :=
        (continuous_snd.comp continuous_fst).eval continuous_snd
      have hg : Continuous fun r : (C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ)) × ℝ≥0 =>
          ((r.1.1, r.2) : C(ℝ≥0, ℝ) × ℝ≥0) :=
        (continuous_fst.comp continuous_fst).prodMk continuous_snd
      have hc := (cont_inv hx).comp hg
      exact isOpen_lt (hc.sub hw).norm continuous_const
  refine ⟨{p | (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m},
    ?_, ?_, ?_⟩
  · have heq : {p : C(ℝ≥0, ℝ) × C(ℝ≥0, ℂ) |
          (∀ q : ℚ, ∀ z, (p, z) ∈ A q ↔ (p, z) ∈ B q) ∧ ∀ t n m, (p, t) ∈ E n m} =
        (⋂ q : ℚ, (Prod.fst '' (A q ∩ (B q)ᶜ))ᶜ ∩ (Prod.fst '' (B q ∩ (A q)ᶜ))ᶜ) ∩
          ⋂ n : ℕ, ⋂ m : ℕ, (Prod.fst '' (univ ∩ (E n m)ᶜ))ᶜ := by
      ext p
      simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_image,
        univ_inter]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun q => ⟨?_, ?_⟩, fun n m => ?_⟩
        · rintro ⟨⟨p', z⟩, ⟨ha, hb⟩, rfl⟩
          exact hb ((h1 q z).1 ha)
        · rintro ⟨⟨p', z⟩, ⟨hb, ha⟩, rfl⟩
          exact ha ((h1 q z).2 hb)
        · rintro ⟨⟨p', t⟩, ht, rfl⟩
          exact ht (h2 t n m)
      · rintro ⟨h1, h2⟩
        refine ⟨fun q z => ⟨fun ha => ?_, fun hb => ?_⟩, fun t n m => ?_⟩
        · by_contra hb
          exact (h1 q).1 ⟨(p, z), ⟨ha, hb⟩, rfl⟩
        · by_contra ha
          exact (h1 q).2 ⟨(p, z), ⟨hb, ha⟩, rfl⟩
        · by_contra ht
          exact h2 n m ⟨(p, t), ht, rfl⟩
    rw [heq]
    refine MeasurableSet.inter (MeasurableSet.iInter fun q => MeasurableSet.inter ?_ ?_)
      (MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_)
    · exact (meas_fst_diff (hAo q) (hBo q)).compl
    · exact (meas_fst_diff (hBo q) (hAo q)).compl
    · exact (meas_fst_diff isOpen_univ (hEo n m)).compl
  · intro w γ h
    exact drvGen_of w γ (dom_eq w γ fun q z => h.1 q z) h.2
  · intro w hw
    let γ : C(ℝ≥0, ℂ) := ⟨radialTip w, hw.1⟩
    have hdom : ∀ t : ℝ≥0, radialDomain w t = connectedComponentIn (D \ γ '' Icc 0 t) 0 :=
      fun t => (hw.2 t).2.2.2.2.2
    refine ⟨γ, fun q z => ?_, fun t n m => ?_⟩
    · change z ∈ radialDomain w (Real.toNNReal q) ↔
        z ∈ connectedComponentIn (D \ γ '' Icc 0 (Real.toNNReal q)) 0
      rw [hdom]
    · have hc : ContinuousOn (radialInv w t) (closure D) := (hw.2 t).1
      have hv : cis (w t) ∈ closure D := RadSew.mem_closure_D_cis _
      have hm : (0 : ℝ) < 1 / (m + 1) := by positivity
      have hn : (0 : ℝ) < 1 / (n + 1) := by positivity
      obtain ⟨δ, hδ, hcd⟩ := Metric.continuousWithinAt_iff.1 (hc _ hv) _ hm
      obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hv _ (lt_min hδ hn)
      rw [dist_comm, lt_min_iff] at hd
      refine ⟨x, hx, ?_, ?_⟩
      · rw [← dist_eq_norm]; exact hd.2
      · have := hcd (subset_closure hx) hd.1
        rwa [dist_eq_norm] at this

end IGBlueprint.PieceRay

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.RadSew IGBlueprint.Lib.N20_0
open Set Filter Topology Metric
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.PieceRay

theorem norm_mobInv_sub_pole {A C : ℝ} (hA : 0 < A) {p z : ℂ} (hp : ‖p‖ = 1) (hz : 0 < z.im)
    {B : ℝ} (hB : ‖z‖ ≤ B) : 2 / ((B + |C|) / A + 1) ≤ ‖mobInv A C p z - p‖ := by
  set q : ℂ := (z - C) / A with hq
  have hne : q + Complex.I ≠ 0 := q_add_I_ne hA hz
  have he : mobInv A C p z - p = p * (-(2 * Complex.I) / (q + Complex.I)) := by
    have : (q - Complex.I) / (q + Complex.I) - 1 = -(2 * Complex.I) / (q + Complex.I) := by
      field_simp
      ring
    rw [mobInv, ← hq, ← this]
    ring
  have hn : ‖mobInv A C p z - p‖ = 2 / ‖q + Complex.I‖ := by
    rw [he, norm_mul, hp, one_mul, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_two]
  rw [hn]
  refine div_le_div_of_nonneg_left zero_le_two (norm_pos_iff.2 hne) ?_
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_I]
  refine add_le_add ?_ le_rfl
  rw [hq, norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
  refine div_le_div_of_nonneg_right ?_ hA.le
  refine (norm_sub_le _ _).trans (add_le_add hB ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem tracedFromGen : TracedFromGen := by
  intro W T hW hT hTπ hcl hg
  have hT0 : 0 ≤ T := hT.le
  have hW' : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 T) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hk : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨θ, hθ0, hθd⟩ := pole_exists hT0 hW' hk (W 0 - π)
  have hθb : ∀ r ∈ Icc (0 : ℝ) T, |θ r - (W 0 - π)| ≤ π / 8 := by
    intro r hr
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact (clampF_abs_le _ hk y (θ y)).trans (by norm_num : (1 : ℝ) / (1 / 2) ≤ 2)) r hr
    rw [Real.norm_eq_abs, hθ0, sub_zero] at this
    linarith [hr.2]
  have hsepk : ∀ r ∈ Icc (0 : ℝ) T, 1 / 2 ≤ Real.sin ((W r.toNNReal - θ r) / 2) := by
    intro r hr
    apply sin_ge_half
    have h1 := abs_lt.1 (hcl r hr)
    have h2 := abs_le.1 (hθb r hr)
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hpole := pole_of_clamp (W := W) hθd hsepk
  have hsep : ∀ r ∈ Icc (0 : ℝ) T, Real.sin ((θ r - W r.toNNReal) / 2) ≠ 0 := by
    intro r hr
    rw [show (θ r - W r.toNNReal) / 2 = -((W r.toNNReal - θ r) / 2) by ring, Real.sin_neg]
    have := hsepk r hr
    intro h; linarith
  obtain ⟨A, C, u, hw, hA0, hC0⟩ :=
    exists_window hT0 hW' hpole hsep (A₀ := 1) one_pos (-(zc θ W 0))
  have hc0 : chordDriver A C θ W u T 0 = 0 := by
    rw [hw.chordDriver_zero, wch, hA0, hC0]; ring
  have hz : shiftW W 0 = W := funext fun r => by simp [shiftW]
  unfold TracedShortWindow
  rw [hz]
  refine ⟨θ, A, C, u, hw, hc0, ?_⟩
  have hUc : Continuous (chordDriver A C θ W u T) := hw.continuous_chordDriver
  have hA : 0 < A 0 := hw.A_pos 0 ⟨le_rfl, hT0⟩
  have hm : StrictMonoOn u (Icc 0 T) := hw.strictMonoOn_u
  have huc := hw.continuousOn_u
  have hu0 := hw.u_zero
  set p : ℂ := cis (θ 0) with hp
  have hpn : ‖p‖ = 1 := by rw [hp, cis, Complex.norm_exp_ofReal_mul_I]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; exact zero_ne_one hpn
  set M0 : ℂ → ℂ := mob (A 0) (C 0) p with hM0
  set M : ℂ → ℂ := mobInv (A 0) (C 0) p with hM
  set τ : ℝ → ℝ := invClock u T with hτ
  have hcont : ∀ t : ℝ≥0, ContinuousOn (radialInv W t) (closure D) := fun t => (hg.2 t).1
  have htipD : ∀ t : ℝ≥0, radialTip W t ∈ closure D := by
    intro t
    have h := ((hcont t) _ (mem_closure_D_cis (W t))).mono subset_closure
    have hmaps : MapsTo (radialInv W t) D D := fun w hw' => radialInv_mem_D hW hw'
    exact h.mem_closure (mem_closure_D_cis (W t)) hmaps
  have hne : ∀ t : ℝ≥0, (t : ℝ) ≤ T → radialTip W t ≠ p := by
    intro t ht heq
    have htm : (t : ℝ) ∈ Icc 0 T := ⟨t.coe_nonneg, ht⟩
    set v := cis (W t) with hv
    have hvD : v ∈ closure D := mem_closure_D_cis _
    have hval : Tendsto (radialInv W t) (𝓝[D] v) (𝓝 p) := by
      rw [← heq]; exact ((hcont t) v hvD).mono subset_closure
    set G : ℂ → ℂ := mob (A t) (C t - wch A C θ W t) (cis (θ t)) with hG
    have hsept : Real.sin ((θ t - W (t : ℝ).toNNReal) / 2) ≠ 0 := hw.sep t htm
    have hGv : G v = 0 := by
      have hc := cay_cis hsept
      simp only [Real.toNNReal_coe] at hc
      simp only [G, mob_eq, v, hc, wch, zc, Real.toNNReal_coe]
      push_cast; ring
    have hpv : cis (θ t) - v ≠ 0 := by
      have := cis_sub_ne hsept
      simpa only [Real.toNNReal_coe] using this
    have hGc : ContinuousAt G v := continuousAt_mob _ _ hpv
    have hsmall : ∀ᶠ w in 𝓝[D] v, ‖G w‖ ≤ 1 := by
      have h := hGc.norm.tendsto
      rw [hGv, norm_zero] at h
      exact nhdsWithin_le_nhds (h.eventually (eventually_le_nhds one_pos))
    obtain ⟨K, hK⟩ := exists_norm_fwdMapInv_sub_le hUc hc0 (t := u t) (hw.u_mem htm).1
    have : NeBot (𝓝[D] v) := mem_closure_iff_nhdsWithin_neBot.1 hvD
    have hev : ∀ᶠ w in 𝓝[D] v, 2 / ((1 + K + |C 0|) / A 0 + 1) ≤ dist (radialInv W t w) p := by
      filter_upwards [hsmall, self_mem_nhdsWithin] with w hsw hwD
      have hGH : G w ∈ QuantumZipper.H := im_mob_pos (hw.A_pos t htm) (norm_cis _)
        (by simpa [D, Metric.mem_ball, dist_zero_right] using hwD)
      have hFH := QuantumZipper.RS.fwdMapInv_mem_H hUc hc0 (hw.u_mem htm).1 hGH
      rw [hw.radialInv_eq hc0 ht hwD, dist_eq_norm]
      refine norm_mobInv_sub_pole hA hpn hFH ?_
      have h1 := hK (G w) hGH
      have h2 := norm_le_norm_add_norm_sub' (QuantumZipper.fwdMapInv (chordDriver A C θ W u T) (u t) (G w))
        (G w)
      linarith
    have hK0 : 0 ≤ K := by
      have h1 := hK Complex.I (show (0 : ℝ) < Complex.I.im by simp)
      exact (norm_nonneg _).trans h1
    have hδ : (0 : ℝ) < 2 / ((1 + K + |C 0|) / A 0 + 1) := by
      have : 0 ≤ (1 + K + |C 0|) / A 0 :=
        div_nonneg (by linarith [abs_nonneg (C 0)]) hA.le
      exact div_pos two_pos (by linarith)
    have hlim := hval.dist (tendsto_const_nhds (x := p))
    rw [dist_self] at hlim
    exact absurd (ge_of_tendsto hlim hev) (not_le.2 hδ)
  have hτ0 : τ 0 = 0 := by
    have h := invClock_clock hT0 huc hm hu0 (s := 0) ⟨le_rfl, hT0⟩
    rwa [hu0] at h
  have hτc : Continuous τ := continuous_invClock hT0 huc hm hu0
  have hτm : Monotone τ := (strictMono_invClock hT0 huc hm hu0).monotone
  have hτs : ∀ s ∈ Icc 0 (u T), τ s ∈ Icc 0 T ∧ u (τ s) = s := fun s hs =>
    invClock_spec hT0 huc hu0 hs
  have hτn : ∀ s ∈ Icc 0 (u T), ((τ s).toNNReal : ℝ) = τ s := fun s hs =>
    Real.coe_toNNReal _ (hτs s hs).1.1
  set η : ℝ → ℂ := fun s => M0 (radialTip W (τ s).toNNReal) with hη
  have hηc : ContinuousOn η (Icc 0 (u T)) := by
    intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Continuous fun s => radialTip W (τ s).toNNReal :=
      hg.1.comp (continuous_real_toNNReal.comp hτc)
    refine (continuousAt_mob _ _ ?_).comp h1.continuousAt
    refine sub_ne_zero.2 (Ne.symm (hne _ ?_))
    rw [hτn s hs]; exact (hτs s hs).1.2
  refine ⟨η, ?_, hηc.mono Ico_subset_Icc_self, fun s hs0 hsT => ?_⟩
  · have h0 : (τ 0).toNNReal = 0 := by rw [hτ0, Real.toNNReal_zero]
    have hs0 : Real.sin ((θ 0 - W (0 : ℝ).toNNReal) / 2) ≠ 0 := hsep 0 ⟨le_rfl, hT0⟩
    have hc := cay_cis hs0
    rw [Real.toNNReal_zero] at hc
    change M0 (radialTip W (τ 0).toNNReal) = 0
    rw [h0, N20_2.radialTip_time_zero (hg.2 0), hM0, mob_eq, hp, hc, hA0, hC0, zc,
      Real.toNNReal_zero]
    push_cast; ring
  have hsm : s ∈ Icc 0 (u T) := ⟨hs0, hsT.le⟩
  obtain ⟨hτsm, huτ⟩ := hτs s hsm
  set t : ℝ≥0 := (τ s).toNNReal with ht
  have htc : (t : ℝ) = τ s := hτn s hsm
  have htT : (t : ℝ) ≤ T := htc ▸ hτsm.2
  have hut : u t = s := by rw [htc, huτ]
  set K : Set ℂ := η '' Icc 0 s with hK
  have hsub : Icc 0 s ⊆ Icc 0 (u T) := Icc_subset_Icc_right hsT.le
  have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn (hηc.mono hsub)
  have htipK : ∀ a : ℝ≥0, a ≤ t → M0 (radialTip W a) ∈ K := by
    intro a ha
    have haT : (a : ℝ) ∈ Icc 0 T := ⟨a.coe_nonneg, (NNReal.coe_le_coe.2 ha).trans htT⟩
    refine ⟨u a, ⟨?_, ?_⟩, ?_⟩
    · have := hm.monotoneOn (left_mem_Icc.2 hT0) haT a.coe_nonneg
      rwa [hu0] at this
    · rw [← hut]
      exact hm.monotoneOn haT ⟨t.coe_nonneg, htT⟩ (NNReal.coe_le_coe.2 ha)
    · change M0 (radialTip W (τ (u a)).toNNReal) = _
      rw [hτ, invClock_clock hT0 huc hm hu0 haT, Real.toNNReal_coe]
  have hKtip : ∀ w ∈ K, ∃ a : ℝ≥0, a ≤ t ∧ M0 (radialTip W a) = w := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨(τ r).toNNReal, ?_, rfl⟩
    exact Real.toNNReal_le_toNNReal (hτm hr.2)
  have hMM0 : ∀ x : ℂ, p - x ≠ 0 → M (M0 x) = x := fun x hx =>
    mobInv_mob hA.ne' hp0 hx
  have hDp : ∀ x ∈ D, p - x ≠ 0 := fun x hx => hw.mem_D_ne hx _
  have hM0H : ∀ x ∈ D, M0 x ∈ QuantumZipper.H := fun x hx => hw.im_mob0_pos hx
  have hMD : ∀ w ∈ QuantumZipper.H, M w ∈ D := by
    intro w hw'
    have := norm_mobInv_lt (C := C 0) hA hpn hw'
    simpa [hM, D, Metric.mem_ball, dist_zero_right] using this
  have hM0M : ∀ w ∈ QuantumZipper.H, M0 (M w) = w := by
    intro w hw'
    exact mob_mobInv hA.ne' hp0 (q_add_I_ne hA hw')
  have htpne : ∀ a : ℝ≥0, a ≤ t → p - radialTip W a ≠ 0 := fun a ha =>
    sub_ne_zero.2 (Ne.symm (hne a ((NNReal.coe_le_coe.2 ha).trans htT)))
  set S : Set ℂ := D \ radialTip W '' Icc 0 t with hS
  have hfS : M0 '' S = QuantumZipper.H \ K := by
    ext w
    constructor
    · rintro ⟨x, ⟨hxD, hxt⟩, rfl⟩
      refine ⟨hM0H x hxD, fun hk => hxt ?_⟩
      obtain ⟨a, ha, he⟩ := hKtip _ hk
      refine ⟨a, ⟨bot_le, ha⟩, ?_⟩
      rw [← hMM0 _ (htpne a ha), he, hMM0 x (hDp x hxD)]
    · rintro ⟨hwH, hwK⟩
      refine ⟨M w, ⟨hMD w hwH, ?_⟩, hM0M w hwH⟩
      rintro ⟨a, ha, he⟩
      refine hwK ?_
      rw [← hM0M w hwH, ← he]
      exact htipK a ha.2
  have hdom : radialDomain W t = connectedComponentIn S 0 := (hg.2 t).2.2.2.2.2
  have h0S : (0 : ℂ) ∈ S := connectedComponentIn_nonempty_iff.1
    ⟨0, hdom ▸ RadGen.zero_mem_radialDomain (RadSew.contW hW t)⟩
  have hcomp : M0 '' radialDomain W t = connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    have h := component_image (f := M0) (g := M) (S := S) (a := 0) h0S
      (fun x hx => (continuousAt_mob _ _ (hDp x hx.1)).continuousWithinAt)
      (by rw [hfS]; exact (continuousOn_mobInv hA p).mono fun w hw' =>
        QuantumZipper.H_subset_Hbar hw'.1)
      (fun x hx => hMM0 x (hDp x hx.1))
    rw [hdom, h, hfS, image_image]
    conv_rhs => rw [← image_id (connectedComponentIn (QuantumZipper.H \ K) (M0 0))]
    exact image_congr fun w hw' => hM0M w (connectedComponentIn_subset _ _ hw').1
  have hhull : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      M0 '' radialDomain W t := by
    ext w
    constructor
    · rintro ⟨hwH, hwn⟩
      refine ⟨M w, ?_, hM0M w hwH⟩
      refine (hw.mem_radialDomain_iff htT (hMD w hwH)).2 ?_
      rw [hut]
      change M0 (M w) ∉ _
      rwa [hM0M w hwH]
    · rintro ⟨x, hx, rfl⟩
      have hxD : x ∈ D := by
        rw [hdom] at hx
        exact (connectedComponentIn_subset _ _ hx).1
      refine ⟨hM0H x hxD, ?_⟩
      have := (hw.mem_radialDomain_iff htT hxD).1 hx
      rwa [hut] at this
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_ball_lt 0 0
  obtain ⟨B, hB⟩ := (InteractingSLE.isBounded_fwdHull hUc s).subset_closedBall 0
  have hfill := H_diff_fillH (A := K) hR (by rwa [hKc.isClosed.closure_eq])
  rw [hKc.isClosed.closure_eq] at hfill
  set Y : ℝ := max R B + 1 with hY
  have hY0 : 0 < Y := by
    have := le_max_left R B
    linarith
  set z0 : ℂ := (Y : ℂ) * Complex.I with hz0
  have hz0H : z0 ∈ QuantumZipper.H := by
    change 0 < z0.im
    simpa [hz0] using hY0
  have hz0n : ‖z0‖ = Y := by
    rw [hz0, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  have h1 := mem_connectedComponentIn_of_le_norm hR hKR hz0H
    (by rw [hz0n]; linarith [le_max_left R B])
  have h2 : z0 ∈ connectedComponentIn (QuantumZipper.H \ K) (M0 0) := by
    rw [← hcomp, ← hhull]
    refine ⟨hz0H, fun h => ?_⟩
    have := hB h
    rw [mem_closedBall, dist_zero_right, hz0n] at this
    linarith [le_max_right R B]
  have hE : QuantumZipper.H \ QuantumZipper.fwdHull (chordDriver A C θ W u T) s =
      QuantumZipper.H \ fillH K := by
    rw [hhull, hcomp, hfill, connectedComponentIn_eq h2, connectedComponentIn_eq h1]
  have hsubH : QuantumZipper.fwdHull (chordDriver A C θ W u T) s ⊆ QuantumZipper.H :=
    fun z hz' => hz'.1
  calc QuantumZipper.fwdHull (chordDriver A C θ W u T) s
      = QuantumZipper.H \ (QuantumZipper.H \
          QuantumZipper.fwdHull (chordDriver A C θ W u T) s) := (sdiff_sdiff_cancel_left hsubH).symm
    _ = QuantumZipper.H \ (QuantumZipper.H \ fillH K) := by rw [hE]
    _ = fillH K := sdiff_sdiff_cancel_left (fillH_subset_H K)

end IGBlueprint.PieceRay

end Piece

section Piece

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N20_0
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped NNReal Real

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

namespace IGBlueprint.PieceRay

theorem meas_fst_diff' {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [SigmaCompactSpace Y]
    [PseudoMetrizableSpace (X × Y)] {A B : Set (X × Y)} (hA : IsOpen A)
    (hB : IsOpen B) : MeasurableSet (Prod.fst '' (A ∩ Bᶜ)) := by
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × Y)
  obtain ⟨F, hFc, -, hFU, -⟩ := hA.exists_iUnion_isClosed
  have heq : Prod.fst '' (A ∩ Bᶜ) =
      ⋃ n : ℕ, ⋃ k : ℕ, Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) := by
    ext x
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨p, ⟨hpA, hpB⟩, rfl⟩
      rw [← hFU, mem_iUnion] at hpA
      obtain ⟨n, hn⟩ := hpA
      have : p.2 ∈ ⋃ k, compactCovering Y k := by rw [iUnion_compactCovering]; trivial
      obtain ⟨k, hk⟩ := mem_iUnion.1 this
      exact ⟨n, k, p, ⟨⟨hn, hpB⟩, trivial, hk⟩, rfl⟩
    · rintro ⟨n, k, p, ⟨⟨hn, hpB⟩, -⟩, rfl⟩
      exact ⟨p, ⟨hFU ▸ mem_iUnion.2 ⟨n, hn⟩, hpB⟩, rfl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k => IsClosed.measurableSet ?_
  haveI : CompactSpace (compactCovering Y k) :=
    isCompact_iff_compactSpace.1 (isCompact_compactCovering Y k)
  have : Prod.fst '' (F n ∩ Bᶜ ∩ univ ×ˢ compactCovering Y k) =
      Prod.fst '' ((fun p : X × compactCovering Y k => (p.1, (p.2 : Y))) ⁻¹' (F n ∩ Bᶜ)) := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, ⟨h1, -, h2⟩, rfl⟩
      exact ⟨(a, ⟨b, h2⟩), h1, rfl⟩
    · rintro ⟨⟨a, b⟩, h1, rfl⟩
      exact ⟨(a, b.1), ⟨h1, trivial, b.2⟩, rfl⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ (((hFc n).inter hB.isClosed_compl).preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

local instance : BorelSpace Sph := ⟨rfl⟩

/-! ### The sphere -/

theorem pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

theorem pt_inj {z w : ℂ} (h : pt z = pt w) : z = w := OnePoint.coe_injective h

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem value_pole : value pole = 0 := rfl

theorem isOpenEmbedding_pt : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe

theorem exists_pt {p : Sph} (hp : p ≠ pole) : ∃ z, pt z = p := OnePoint.ne_infty_iff_exists.1 hp

theorem pt_value {p : Sph} (hp : p ≠ pole) : pt (value p) = p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  rfl

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := exists_pt hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem measurable_value : Measurable value :=
  measurable_of_continuousOn_compl_singleton pole fun _ hp =>
    (continuousAt_value hp).continuousWithinAt

theorem far_nhds (R : ℝ) : (pt '' closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 pole :=
  (((isCompact_closedBall _ _).image isOpenEmbedding_pt.continuous).isClosed.isOpen_compl).mem_nhds
    (by rintro ⟨z, -, hz⟩; exact pt_ne_pole z hz)

theorem continuousAt_invValue {p : Sph} (hp : p ≠ pt 0) :
    ContinuousAt (fun y => (value y)⁻¹) p := by
  by_cases h : p = pole
  · subst h
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [far_nhds (2 / δ)] with y hy
    rw [value_pole, inv_zero, dist_zero_right, norm_inv]
    by_cases hy' : y = pole
    · rw [hy', value_pole, norm_zero, inv_zero]; exact hδ
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      rw [value_pt]
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      exact inv_lt_of_inv_lt₀ hδ h2
  · obtain ⟨w, rfl⟩ := exists_pt h
    have hw : w ≠ 0 := fun h0 => hp (by rw [h0])
    exact (continuousAt_value h).inv₀ (by rwa [value_pt])

/-! ### Holomorphic maps into the sphere -/

def Hol (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ z ∈ V, g z ≠ pole → DifferentiableAt ℂ (fun x => value (g x)) z

def qc (c : ℚ × ℚ) : ℂ := ⟨c.1, c.2⟩

theorem exists_rat_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ c : ℚ × ℚ, ∃ r : ℚ, 0 < (r : ℝ) ∧ z ∈ ball (qc c) r ∧ closedBall (qc c) r ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 8 < z.re + ε / 8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 8 < z.im + ε / 8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hd : dist z (qc (a, b)) ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |(z - qc (a, b)).re| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_re]; constructor <;> linarith
    have h2 : |(z - qc (a, b)).im| ≤ ε / 8 := by
      rw [abs_le]; simp only [qc, Complex.sub_im]; constructor <;> linarith
    linarith
  refine ⟨(a, b), r, by linarith, mem_ball.2 (lt_of_le_of_lt hd hr1), fun x hx => hsub ?_⟩
  rw [mem_ball]
  have := dist_triangle x (qc (a, b)) z
  rw [dist_comm (qc (a, b)) z] at this
  linarith [mem_closedBall.1 hx]

def CauchyAt (g : ℂ → Sph) (c : ℂ) (r : ℝ) (w : ℂ) : Prop :=
  (2 * π * Complex.I : ℂ)⁻¹ • (∮ z in C(c, r), (z - w)⁻¹ • value (g z)) = value (g w)

def CauchyCond (g : ℂ → Sph) (V : Set ℂ) : Prop :=
  ∀ (c : ℚ × ℚ) (r : ℚ), 0 < (r : ℝ) → closedBall (qc c) r ⊆ V →
    (∀ z ∈ closedBall (qc c) (r : ℝ), g z ≠ pole) →
    ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) → CauchyAt g (qc c) r (denseSeq ℂ n)

theorem hol_iff {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V) :
    Hol g V ↔ CauchyCond g V := by
  constructor
  · intro h c r hr hsub hne n hn
    have d : DifferentiableOn ℂ (fun x => value (g x)) (closedBall (qc c) r) := fun z hz =>
      (h z (hsub hz) (hne z hz)).differentiableWithinAt
    exact (d.diffContOnCl_ball subset_rfl).two_pi_i_inv_smul_circleIntegral_sub_inv_smul hn
  · intro h z hz hp
    have hW : IsOpen (V ∩ g ⁻¹' {pole}ᶜ) :=
      hg.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
    obtain ⟨c, r, hr, hzb, hsub⟩ := exists_rat_disc hW ⟨hz, hp⟩
    set f : ℂ → ℂ := fun x => value (g x) with hf
    have hfc : ContinuousOn f (closedBall (qc c) r) := fun x hx =>
      (continuousAt_value (hsub hx).2).comp_continuousWithinAt
        ((hg x (hsub hx).1).mono fun y hy => (hsub hy).1)
    set R : ℝ≥0 := ⟨r, hr.le⟩ with hR
    have hRr : (R : ℝ) = r := rfl
    have hci : CircleIntegrable f (qc c) R :=
      (hfc.mono sphere_subset_closedBall).circleIntegrable hr.le
    set F : ℂ → ℂ := fun w => (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(qc c, R), (z - w)⁻¹ • f z
      with hF
    have hps := hasFPowerSeriesOn_cauchy_integral hci (show 0 < R from hr)
    have hFd : ∀ w ∈ ball (qc c) (r : ℝ), DifferentiableAt ℂ F w := by
      intro w hw
      refine (hps.analyticAt_of_mem ?_).differentiableAt
      rw [Metric.eball_coe]
      exact hw
    have heq : EqOn F f (ball (qc c) r) := by
      refine EqOn.of_subset_closure (s := ball (qc c) r ∩ range (denseSeq ℂ)) ?_
        (fun w hw => (hFd w hw).continuousAt.continuousWithinAt)
        (hfc.mono ball_subset_closedBall) inter_subset_left
        ((denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
      rintro w ⟨hw, n, rfl⟩
      exact h c r hr (fun x hx => (hsub hx).1) (fun x hx => (hsub hx).2) n hw
    exact (hFd z hzb).congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzb))

/-- An injective holomorphic map into the sphere is open. -/
theorem image_nhds {g : ℂ → Sph} {V : Set ℂ} (hV : IsOpen V) (hg : ContinuousOn g V)
    (hi : InjOn g V) (hh : Hol g V) {a : ℂ} (ha : a ∈ V) {W : Set ℂ} (hW : W ∈ 𝓝 a) :
    g '' (V ∩ W) ∈ 𝓝 (g a) := by
  have hga : ContinuousAt g a := hg.continuousAt (hV.mem_nhds ha)
  by_cases hp : g a = pole
  · have h0 : g a ≠ pt 0 := by rw [hp]; exact (pt_ne_pole 0).symm
    have hN : V ∩ W ∩ g ⁻¹' {pt 0}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds h0))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have haB : a ∈ ball a ε := mem_ball_self hε
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set k : ℂ → ℂ := fun x => (value (g x))⁻¹ with hk
    have hka : k a = 0 := by simp only [hk, hp, value_pole, inv_zero]
    have hne : ∀ x ∈ ball a ε, x ≠ a → g x ≠ pole := fun x hx hxa h =>
      hxa (hi (hBV hx) ha (h.trans hp.symm))
    have hk0 : ∀ x ∈ ball a ε, x ≠ a → value (g x) ≠ 0 := by
      intro x hx hxa h
      have := pt_value (hne x hx hxa)
      rw [h] at this
      exact (hsub hx).2 this.symm
    have hkd : DifferentiableOn ℂ k (ball a ε) := by
      refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
        (isOpen_ball.mem_nhds haB)).1 ⟨fun x hx => ?_, ?_⟩
      · have hxa : x ≠ a := hx.2
        exact ((hh x (hBV hx.1) (hne x hx.1 hxa)).inv (hk0 x hx.1 hxa)).differentiableWithinAt
      · exact (continuousAt_invValue h0).comp hga
    have hki : InjOn k (ball a ε) := by
      intro x hx y hy h
      by_cases hxa : x = a
      · by_contra hxy
        have hya : y ≠ a := fun h' => hxy (hxa.trans h'.symm)
        rw [hxa, hka] at h
        exact inv_ne_zero (hk0 y hy hya) h.symm
      · have hya : y ≠ a := by
          intro h'
          rw [h', hka] at h
          exact inv_ne_zero (hk0 x hx hxa) h
        refine hi (hBV hx) (hBV hy) ?_
        rw [← pt_value (hne x hx hxa), ← pt_value (hne y hy hya), inv_injective h]
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hkd hki isOpen_ball
      subset_rfl
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hopen 0 ⟨a, haB, hka⟩
    rw [hp]
    refine mem_of_superset (far_nhds (2 / δ)) fun y hy => ?_
    by_cases hy' : y = pole
    · exact ⟨a, ⟨ha, mem_of_mem_nhds hW⟩, hp.trans hy'.symm⟩
    · obtain ⟨w, rfl⟩ := exists_pt hy'
      have h1 : 2 / δ < ‖w‖ := by
        by_contra h1
        exact hy ⟨w, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      have h2 : δ⁻¹ < ‖w‖ :=
        lt_of_le_of_lt (by rw [inv_eq_one_div]; gcongr; norm_num) h1
      have hw0 : w ≠ 0 := norm_pos_iff.1 ((inv_pos.2 hδ).trans h2)
      obtain ⟨x, hx, hxw⟩ := hδs (show w⁻¹ ∈ ball (0 : ℂ) δ by
        rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h2)
      have hxa : x ≠ a := by
        intro h
        rw [h, hka] at hxw
        exact inv_ne_zero hw0 hxw.symm
      refine ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, ?_⟩
      rw [← pt_value (hne x hx hxa), inv_injective hxw]
  · have hN : V ∩ W ∩ g ⁻¹' {pole}ᶜ ∈ 𝓝 a :=
      inter_mem (inter_mem (hV.mem_nhds ha) hW)
        (hga.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hp))
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
    have hBV : ball a ε ⊆ V := fun x hx => (hsub hx).1.1
    set h : ℂ → ℂ := fun x => value (g x) with hh'
    have hd : DifferentiableOn ℂ h (ball a ε) := fun x hx =>
      (hh x (hBV hx) (hsub hx).2).differentiableWithinAt
    have hinj : InjOn h (ball a ε) := fun x hx y hy e => by
      refine hi (hBV hx) (hBV hy) ?_
      have e' : value (g x) = value (g y) := e
      rw [← pt_value (hsub hx).2, ← pt_value (hsub hy).2, e']
    have hopen := QuantumZipper.CA.isOpen_image_of_injOn isOpen_ball hd hinj isOpen_ball
      subset_rfl
    have h2 : pt '' (h '' ball a ε) ∈ 𝓝 (g a) :=
      (isOpenEmbedding_pt.isOpenMap _ hopen).mem_nhds
        ⟨h a, mem_image_of_mem h (mem_ball_self hε), pt_value hp⟩
    refine mem_of_superset h2 ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨hBV hx, (hsub hx).1.2⟩, (pt_value (hsub hx).2).symm⟩

theorem closure_image_pt {V : Set ℂ} (hb : closure V ⊆ closedBall 0 1) :
    closure (pt '' V) = pt '' closure V := by
  have hc : IsCompact (closure V) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure)
      (hc.image isOpenEmbedding_pt.continuous).isClosed)
    (image_closure_subset_closure_image isOpenEmbedding_pt.continuous)

/-- What an extended uniformization says about the map of the plane set. -/
theorem ext_facts {V : Set ℂ} {U : Set Sph} {f : SphereMap} (hV : IsOpen V)
    (hb : closure V ⊆ closedBall 0 1) (hf : Extended f (pt '' V) U) :
    ContinuousOn (fun z => f (pt z)) (closure V) ∧ BijOn (fun z => f (pt z)) V U ∧
      Hol (fun z => f (pt z)) V ∧ (∀ x ∈ closure V, x ∉ V → f (pt x) ∉ U) := by
  have hc : ContinuousOn (fun z => f (pt z)) (closure V) := by
    refine hf.2.comp isOpenEmbedding_pt.continuous.continuousOn fun z hz => ?_
    rw [closure_image_pt hb]
    exact mem_image_of_mem pt hz
  have hbij : BijOn (fun z => f (pt z)) V U :=
    hf.1.2.2.1.comp (InjOn.bijOn_image fun _ _ _ _ h => pt_inj h)
  have hh : Hol (fun z => f (pt z)) V := fun z hz hp =>
    hf.1.2.2.2.2 z (mem_image_of_mem pt hz) hp
  refine ⟨hc, hbij, hh, fun x hx hxV hU => ?_⟩
  obtain ⟨a, ha, hax⟩ := hbij.surjOn hU
  have hax' : a ≠ x := fun h => hxV (h ▸ ha)
  set δ : ℝ := dist a x / 2 with hδ
  have hδ0 : 0 < δ := half_pos (dist_pos.2 hax')
  have hW : (closedBall x δ)ᶜ ∈ 𝓝 a := by
    refine isClosed_closedBall.isOpen_compl.mem_nhds fun h => ?_
    rw [mem_closedBall] at h
    linarith
  have hN := image_nhds hV (hc.mono subset_closure) hbij.injOn hh ha hW
  change _ ∈ 𝓝 (f (pt a)) at hN
  rw [show f (pt a) = f (pt x) from hax] at hN
  have h1 : ∀ᶠ y in 𝓝[closure V] x, f (pt y) ∈ (fun z => f (pt z)) '' (V ∩ (closedBall x δ)ᶜ) :=
    (hc x hx).eventually_mem hN
  have h2 : ∀ᶠ y in 𝓝[closure V] x, y ∈ ball x δ :=
    nhdsWithin_le_nhds (ball_mem_nhds x hδ0)
  have : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.1 hx
  obtain ⟨y, ⟨hy1, hy2⟩, hyV⟩ := (((h1.and h2).filter_mono
    (nhdsWithin_mono x subset_closure)).and self_mem_nhdsWithin).exists
  obtain ⟨y', ⟨hy'V, hy'W⟩, hy'⟩ := hy1
  have := hbij.injOn hy'V hyV hy'
  rw [this] at hy'W
  exact hy'W (ball_subset_closedBall hy2)

open Classical in
/-- The sphere map given by a plane map on a plane set, `pole` elsewhere. -/
noncomputable def extS (g : ℂ → Sph) (S : Set ℂ) : SphereMap := fun y =>
  y.elim pole (fun z => if z ∈ S then g z else pole)

theorem extS_pt {g : ℂ → Sph} {S : Set ℂ} {z : ℂ} (h : z ∈ S) : extS g S (pt z) = g z := if_pos h

theorem extS_off {g : ℂ → Sph} {S : Set ℂ} {y : Sph} (h : y ∉ pt '' S) : extS g S y = pole := by
  by_cases hy : y = pole
  · rw [hy]; rfl
  · obtain ⟨w, rfl⟩ := exists_pt hy
    exact if_neg fun hw => h (mem_image_of_mem pt hw)

theorem extS_extended {V : Set ℂ} {U : Set Sph} {g : ℂ → Sph} (hV : IsOpen V)
    (hVc : IsConnected V) (hb : closure V ⊆ closedBall 0 1) (hU : IsRegion U)
    (hc : ContinuousOn g (closure V)) (hm : MapsTo g V U) (hbd : ∀ x ∈ closure V, x ∉ V → g x ∉ U)
    (hi : InjOn g V) (hh : Hol g V) : Extended (extS g (closure V)) (pt '' V) U := by
  have hcV : ContinuousOn g V := hc.mono subset_closure
  have hsurj : SurjOn g V U := by
    have hopen : IsOpen (g '' V) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      have := image_nhds hV hcV hi hh ha (W := univ) univ_mem
      rwa [inter_univ] at this
    have hK : IsCompact (closure V) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hb
    obtain ⟨a, ha⟩ := hVc.nonempty
    refine IsPreconnected.subset_left_of_subset_union hopen
      (hK.image_of_continuousOn hc).isClosed.isOpen_compl ?_ ?_ ⟨g a, hm ha, a, ha, rfl⟩
      hU.2.isPreconnected
    · exact disjoint_compl_right.mono_left (image_mono subset_closure)
    · intro y hy
      by_cases h : y ∈ g '' closure V
      · obtain ⟨x, hx, rfl⟩ := h
        by_cases hxV : x ∈ V
        · exact Or.inl ⟨x, hxV, rfl⟩
        · exact absurd hy (hbd x hx hxV)
      · exact Or.inr h
  have he : ∀ z ∈ closure V, extS g (closure V) (pt z) = g z := fun z hz => extS_pt hz
  have hco : ContinuousOn (extS g (closure V)) (pt '' closure V) := by
    have h1 : ContinuousOn (fun y => g (value y)) (pt '' closure V) := by
      refine hc.comp (fun y hy => ?_) ?_
      · obtain ⟨z, -, rfl⟩ := hy
        exact (continuousAt_value (pt_ne_pole z)).continuousWithinAt
      · rintro _ ⟨z, hz, rfl⟩
        exact hz
    refine h1.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    exact he z hz
  refine ⟨⟨⟨isOpenEmbedding_pt.isOpenMap _ hV,
    hVc.image _ isOpenEmbedding_pt.continuous.continuousOn⟩, hU, ⟨?_, ?_, ?_⟩,
    hco.mono (image_mono subset_closure), ?_⟩, by rwa [closure_image_pt hb]⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [he z (subset_closure hz)]
    exact hm hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [he z (subset_closure hz), he w (subset_closure hw)] at h
    rw [hi hz hw h]
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hsurj hy
    exact ⟨pt z, mem_image_of_mem pt hz, he z (subset_closure hz)⟩
  · rintro z ⟨w, hw, hwz⟩ hp
    have hz : z ∈ V := pt_inj hwz ▸ hw
    rw [he z (subset_closure hz)] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    change value (extS g (closure V) (pt x)) = value (g x)
    rw [he x (subset_closure hx)]

/-! ### Borel sets of codes -/

section Codes

variable {Q K : Type} [TopologicalSpace K]

noncomputable def gq (π0 : Q × ℂ → K) (q : Q) (G : C(K, Sph)) (x : ℂ) : Sph := G (π0 (q, x))

def Code (π0 : Q × ℂ → K) (V Cl : Set (Q × ℂ)) (O : Set (Q × Sph)) : Set (Q × C(K, Sph)) :=
  {p | (∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O) ∧
    (∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O) ∧
    InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V} ∧
    CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}}

theorem meas_circ {α : Type*} [MeasurableSpace α] (c : ℂ) (r : ℝ) (f : α → ℂ → ℂ)
    (hf : Measurable (fun p : α × ℝ => f p.1 (circleMap c r p.2))) :
    Measurable (fun a => ∮ z in C(c, r), f a z) := by
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * π)))
    (f := fun p : α × ℝ => deriv (circleMap c r) p.2 • f p.1 (circleMap c r p.2)) ?_).measurable
  exact ((((measurable_deriv (circleMap c r)).comp measurable_snd).smul hf)).stronglyMeasurable

variable [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q] [SecondCountableTopology Q]
  [MetrizableSpace Q] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

theorem meas_code {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {W : Set (Q × ℂ)}
    (hW : IsOpen W) (hπ : ContinuousOn π0 W) (hπm : Measurable π0) (hV : IsOpen V)
    (hCl : IsClosed Cl) (hVW : V ⊆ W) (hClW : Cl ⊆ W) (hO : IsOpen O) :
    MeasurableSet (Code π0 V Cl O) := by
  have hg : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => gq π0 r.1.1 r.1.2 r.2)
      {r | (r.1.1, r.2) ∈ W} := by
    have h1 : ContinuousOn (fun r : (Q × C(K, Sph)) × ℂ => π0 (r.1.1, r.2))
        {r | (r.1.1, r.2) ∈ W} :=
      hπ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun r hr => hr
    exact continuous_eval.comp_continuousOn
      ((continuous_snd.comp continuous_fst).continuousOn.prodMk h1)
  have hWo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W} :=
    hW.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hAo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ W ∧
      (r.1.1, gq π0 r.1.1 r.1.2 r.2) ∈ O} :=
    ((continuous_fst.comp continuous_fst).continuousOn.prodMk hg).isOpen_inter_preimage hWo hO
  have hVo : IsOpen {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ V} :=
    hV.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hClc : IsClosed {r : (Q × C(K, Sph)) × ℂ | (r.1.1, r.2) ∈ Cl} :=
    hCl.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have h1 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ V → (p.1, gq π0 p.1 p.2 x) ∈ O} := by
    have := (meas_fst_diff' hVo hAo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨hx, hn⟩ rfl
      exact hn (hVW hx) (h x hx)
    · intro h x hx
      by_contra hn
      exact h (p, x) ⟨hx, fun _ ho => hn ho⟩ rfl
  have h2 : MeasurableSet {p : Q × C(K, Sph) |
      ∀ x, (p.1, x) ∈ Cl → (p.1, x) ∉ V → (p.1, gq π0 p.1 p.2 x) ∉ O} := by
    have := (meas_fst_diff' hAo (hVo.union hClc.isOpen_compl)).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
      not_and]
    constructor
    · rintro h ⟨p', x⟩ ⟨⟨-, hx⟩, hn⟩ rfl
      rw [not_or, not_not] at hn
      exact h x hn.2 hn.1 hx
    · intro h x hx hxV hxO
      refine h (p, x) ⟨⟨hClW hx, hxO⟩, ?_⟩ rfl
      rw [not_or, not_not]
      exact ⟨hxV, hx⟩
  have h3 : MeasurableSet {p : Q × C(K, Sph) |
      InjOn (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    set A : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      {r | (r.1.1, r.2.1) ∈ V ∧ (r.1.1, r.2.2) ∈ V ∧ r.2.1 ≠ r.2.2} with hA
    have hc1 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.1) :=
      continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    have hc2 : Continuous fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => (r.1, r.2.2) :=
      continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    have hAo' : IsOpen A :=
      (hVo.preimage hc1).and ((hVo.preimage hc2).and
        (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))
    set B : Set ((Q × C(K, Sph)) × (ℂ × ℂ)) :=
      A ∩ {r | gq π0 r.1.1 r.1.2 r.2.1 ≠ gq π0 r.1.1 r.1.2 r.2.2} with hB
    have hBo : IsOpen B := by
      have hf1 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.1) A :=
        hg.comp hc1.continuousOn fun r hr => hVW hr.1
      have hf2 : ContinuousOn (fun r : (Q × C(K, Sph)) × (ℂ × ℂ) => gq π0 r.1.1 r.1.2 r.2.2) A :=
        hg.comp hc2.continuousOn fun r hr => hVW hr.2.1
      exact (hf1.prodMk hf2).isOpen_inter_preimage hAo'
        (t := {w : Sph × Sph | w.1 ≠ w.2}) (isOpen_ne_fun continuous_fst continuous_snd)
    have := (meas_fst_diff' hAo' hBo).compl
    convert this using 1
    ext p
    simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, not_exists, not_and]
    constructor
    · rintro h ⟨p', x, y⟩ ⟨hr, hn⟩ rfl
      exact hn ⟨hr, fun e => hr.2.2 (h hr.1 hr.2.1 e)⟩
    · intro h x hx y hy e
      by_contra hxy
      exact h (p, x, y) ⟨⟨hx, hy, hxy⟩, fun hh => hh.2 e⟩ rfl
  have hev : ∀ x : ℂ, Measurable fun p : Q × C(K, Sph) => gq π0 p.1 p.2 x := fun x =>
    continuous_eval.measurable.comp (measurable_snd.prodMk
      (hπm.comp (measurable_fst.prodMk measurable_const)))
  have h4 : MeasurableSet {p : Q × C(K, Sph) |
      CauchyCond (gq π0 p.1 p.2) {x | (p.1, x) ∈ V}} := by
    unfold CauchyCond
    simp only [setOf_forall]
    refine MeasurableSet.iInter fun c => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_
    have hsub : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have := (meas_fst_diff' isOpen_univ (hVo.union hb)).compl
      convert this using 1
      ext p
      simp only [mem_setOf_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_union, not_exists,
        not_and, mem_univ, true_and]
      constructor
      · rintro h ⟨p', x⟩ hn rfl
        rw [not_or, not_not] at hn
        exact hn.1 (h hn.2)
      · intro h x hx
        by_contra hxV
        refine h (p, x) ?_ rfl
        rw [not_or, not_not]
        exact ⟨hxV, hx⟩
    have hpole : MeasurableSet {p : Q × C(K, Sph) |
        closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} := by
      have hb : IsOpen {r' : (Q × C(K, Sph)) × ℂ | r'.2 ∉ closedBall (qc c) (r : ℝ)} :=
        isClosed_closedBall.isOpen_compl.preimage continuous_snd
      have hP : IsOpen ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
          (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ) :=
        hg.isOpen_inter_preimage hWo isClosed_singleton.isOpen_compl
      have h5 := (meas_fst_diff' hVo (hP.union hb)).compl
      have e : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ := by
        ext p
        simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
        tauto
      have e2 : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            {p | ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole} =
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}} ∩
            (Prod.fst '' ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ V} ∩
              ({r' : (Q × C(K, Sph)) × ℂ | (r'.1.1, r'.2) ∈ W} ∩
                (fun r' => gq π0 r'.1.1 r'.1.2 r'.2) ⁻¹' {pole}ᶜ ∪
                {r' | r'.2 ∉ closedBall (qc c) (r : ℝ)})ᶜ))ᶜ := by
        ext p
        simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, and_congr_right_iff]
        intro hs
        constructor
        · rintro h ⟨⟨p', x⟩, ⟨hxV, hn⟩, rfl⟩
          refine hn ?_
          by_cases hx : x ∈ closedBall (qc c) (r : ℝ)
          · exact Or.inl ⟨hVW hxV, h x hx⟩
          · exact Or.inr hx
        · intro h z hz hzp
          refine h ⟨(p, z), ⟨hs hz, ?_⟩, rfl⟩
          rintro (hh | hh)
          · exact hh.2 hzp
          · exact hh hz
      rw [e, e2]
      exact (hsub.inter h5).union hsub.compl
    have hC : MeasurableSet {p : Q × C(K, Sph) | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
        CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      simp only [setOf_forall]
      refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => ?_
      refine measurableSet_eq_fun ?_ (measurable_value.comp (hev _))
      refine (continuous_const_smul ((2 * Real.pi * Complex.I : ℂ)⁻¹)).measurable.comp
        (meas_circ _ _ (fun (p : Q × C(K, Sph)) z =>
          (z - denseSeq ℂ n)⁻¹ • value (gq π0 p.1 p.2 z)) ?_)
      have m1 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          (circleMap (qc c) (r : ℝ) p.2 - denseSeq ℂ n)⁻¹ :=
        (((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).inv
      have m2 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          π0 (p.1.1, circleMap (qc c) (r : ℝ) p.2) :=
        hπm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((continuous_circleMap _ _).measurable.comp measurable_snd))
      have m3 : Measurable fun p : C(K, Sph) × K => p.1 p.2 := continuous_eval.measurable
      have m4 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2) :=
        m3.comp ((measurable_snd.comp measurable_fst).prodMk m2)
      have m5 : Measurable fun p : (Q × C(K, Sph)) × ℝ =>
          value (gq π0 p.1.1 p.1.2 (circleMap (qc c) (r : ℝ) p.2)) := measurable_value.comp m4
      exact m1.smul m5
    have : {p : Q × C(K, Sph) | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
          (∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole) →
          ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} =
        {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V} →
            ∀ z ∈ closedBall (qc c) (r : ℝ), gq π0 p.1 p.2 z ≠ pole}ᶜ ∪
          {p | closedBall (qc c) (r : ℝ) ⊆ {x | (p.1, x) ∈ V}}ᶜ ∪
          {p | ∀ n : ℕ, denseSeq ℂ n ∈ ball (qc c) (r : ℝ) →
            CauchyAt (gq π0 p.1 p.2) (qc c) r (denseSeq ℂ n)} := by
      ext p
      simp only [mem_setOf_eq, mem_union, mem_compl_iff]
      tauto
    exact this ▸ (hpole.compl.union hsub.compl).union hC
  exact h1.inter (h2.inter (h3.inter h4))

end Codes

section Sound

variable {Q K : Type} [TopologicalSpace K]

theorem code_sound {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hVc : IsConnected Vq) (hb : closure Vq ⊆ closedBall 0 1) (hU : IsRegion U)
    (hπ : ContinuousOn (fun x => π0 (q, x)) (closure Vq)) (h : (q, G) ∈ Code π0 V Cl O) :
    Extended (extS (gq π0 q G) (closure Vq)) (pt '' Vq) U := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [hs] at h3 h4
  have hc : ContinuousOn (gq π0 q G) (closure Vq) := G.continuous.comp_continuousOn hπ
  refine extS_extended hV hVc hb hU hc (fun x hx => (hOq _).1 (h1 x ((hVq x).2 hx)))
    (fun x hx hxV hU' => h2 x ((hClq x).2 hx) (fun hh => hxV ((hVq x).1 hh)) ((hOq _).2 hU'))
    h3 ((hol_iff hV (hc.mono subset_closure)).2 h4)

theorem code_complete {π0 : Q × ℂ → K} {V Cl : Set (Q × ℂ)} {O : Set (Q × Sph)} {q : Q}
    {G : C(K, Sph)} {Vq : Set ℂ} {U : Set Sph} {f : SphereMap} (hVq : ∀ x, (q, x) ∈ V ↔ x ∈ Vq)
    (hClq : ∀ x, (q, x) ∈ Cl ↔ x ∈ closure Vq) (hOq : ∀ y, (q, y) ∈ O ↔ y ∈ U)
    (hV : IsOpen Vq) (hb : closure Vq ⊆ closedBall 0 1) (hf : Extended f (pt '' Vq) U)
    (hG : ∀ x ∈ closure Vq, gq π0 q G x = f (pt x)) : (q, G) ∈ Code π0 V Cl O := by
  have hs : {x | (q, x) ∈ V} = Vq := Set.ext hVq
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts hV hb hf
  have hGV : EqOn (gq π0 q G) (fun x => f (pt x)) Vq := fun x hx => hG x (subset_closure hx)
  have hcont : ContinuousOn (gq π0 q G) Vq := (hc.mono subset_closure).congr hGV
  refine ⟨fun x hx => ?_, fun x hx hxV hU => ?_, ?_, ?_⟩
  · have hx' := (hVq x).1 hx
    rw [hOq, hGV hx']
    exact hbij.mapsTo hx'
  · have hx' := (hClq x).1 hx
    rw [hOq, hG x hx'] at hU
    exact hbd x hx' (fun h => hxV ((hVq x).2 h)) hU
  · rw [hs]
    exact hbij.injOn.congr hGV.symm
  · rw [hs]
    refine (hol_iff hV hcont).1 fun z hz hp => ?_
    rw [hGV hz] at hp
    refine (hh z hz hp).congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz] with x hx
    rw [hGV hx]

end Sound

/-! ### Uniqueness of the disc map and of the ring map -/

theorem disk_unique {g1 g2 : ℂ → Sph} {U : Set Sph} (hU : pole ∉ U)
    (h1 : BijOn g1 (ball 0 1) U) (h2 : BijOn g2 (ball 0 1) U) (d1 : Hol g1 (ball 0 1))
    (d2 : Hol g2 (ball 0 1)) (z1 : g1 0 = pt 0) (z2 : g2 0 = pt 0)
    (p1 : 0 < (deriv (fun x => value (g1 x)) 0).re ∧ (deriv (fun x => value (g1 x)) 0).im = 0)
    (p2 : 0 < (deriv (fun x => value (g2 x)) 0).re ∧ (deriv (fun x => value (g2 x)) 0).im = 0) :
    EqOn g1 g2 (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have key : ∀ {a b : ℂ → Sph}, BijOn a (ball 0 1) U → BijOn b (ball 0 1) U →
      Hol a (ball 0 1) → Hol b (ball 0 1) → a 0 = pt 0 → b 0 = pt 0 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ x ∈ ball (0 : ℂ) 1, b (h x) = a x := by
    intro a b ha hb da db a0 b0
    have hne : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → ∀ x ∈ ball (0 : ℂ) 1, c x ≠ pole :=
      fun hc x hx h => hU (h ▸ hc.mapsTo hx)
    have hdv : ∀ {c : ℂ → Sph}, BijOn c (ball 0 1) U → Hol c (ball 0 1) →
        DifferentiableOn ℂ (fun x => value (c x)) (ball 0 1) := fun hc dc x hx =>
      (dc x hx (hne hc x hx)).differentiableWithinAt
    have hbv : InjOn (fun x => value (b x)) (ball 0 1) := fun x hx y hy e => by
      refine hb.injOn hx hy ?_
      have e' : value (b x) = value (b y) := e
      rw [← pt_value (hne hb x hx), ← pt_value (hne hb y hy), e']
    set E := QuantumZipper.CA.univalentOPH isOpen_ball (hdv hb db) hbv with hE
    have himg : ∀ x ∈ ball (0 : ℂ) 1, value (a x) ∈ (fun x => value (b x)) '' ball 0 1 := by
      intro x hx
      obtain ⟨y, hy, e⟩ := hb.surjOn (ha.mapsTo hx)
      exact ⟨y, hy, by simp only [e]⟩
    refine ⟨fun x => E.symm (value (a x)), ?_, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · exact (QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball (hdv hb db)
        hbv).comp (hdv ha da) himg
    · exact E.map_target (himg x hx)
    · have := QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball (hdv hb db) hbv h0
      simpa only [a0, b0, value_pt] using this
    · have h := QuantumZipper.CA.univalentOPH_apply_symm_apply isOpen_ball (hdv hb db) hbv
        (himg x hx)
      have hm : E.symm (value (a x)) ∈ ball (0 : ℂ) 1 := E.map_target (himg x hx)
      have e' : value (b (E.symm (value (a x)))) = value (a x) := h
      exact (pt_value (hne hb _ hm)).symm.trans
        ((congrArg pt e').trans (pt_value (hne ha x hx)))
  obtain ⟨h, hd, hm, h00, he⟩ := key h1 h2 d1 d2 z1 z2
  obtain ⟨k, kd, km, k0, ke⟩ := key h2 h1 d2 d1 z2 z1
  have hkh : ∀ x ∈ ball (0 : ℂ) 1, k (h x) = x := fun x hx =>
    h1.injOn (km (hm hx)) hx ((ke _ (hm hx)).trans (he x hx))
  have hnorm : ∀ x ∈ ball (0 : ℂ) 1, ‖h x‖ = ‖x‖ := by
    intro x hx
    have hx' : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
    refine le_antisymm (Complex.norm_le_norm_of_mapsTo_ball hd
      (hm.mono_right ball_subset_closedBall) h00 hx') ?_
    have := Complex.norm_le_norm_of_mapsTo_ball kd (km.mono_right ball_subset_closedBall) k0
      (mem_ball_zero_iff.1 (hm hx))
    rwa [hkh x hx] at this
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hsl : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hd
  have hsn : ∀ x ∈ ball (0 : ℂ) 1, x ≠ 0 → ‖dslope h 0 x‖ = 1 := by
    intro x hx hx0
    rw [dslope_of_ne _ hx0, slope_def_field, h00, sub_zero, sub_zero, norm_div, hnorm x hx,
      div_self (norm_ne_zero_iff.2 hx0)]
  have hle : ∀ x ∈ ball (0 : ℂ) 1, ‖dslope h 0 x‖ ≤ 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, dslope_same]
      exact Complex.norm_deriv_le_one_of_mapsTo_ball hd
        (by rw [h00]; exact hm.mono_right ball_subset_closedBall) one_pos
    · exact (hsn x hx hx0).le
  have hmax : IsMaxOn (norm ∘ dslope h 0) (ball 0 1) (1 / 2) := by
    intro x hx
    change ‖dslope h 0 x‖ ≤ ‖dslope h 0 (1 / 2)‖
    rw [hsn (1 / 2) hhalf (by norm_num)]
    exact hle x hx
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hsl hhalf hmax
  set lam : ℂ := dslope h 0 (1 / 2) with hlam
  have hlin : ∀ x ∈ ball (0 : ℂ) 1, h x = lam * x := by
    intro x hx
    have h5 := sub_smul_dslope h 0 x
    rw [hconst hx, sub_zero, h00, sub_zero] at h5
    rw [← h5, smul_eq_mul, mul_comm]
    rfl
  have hlam1 : ‖lam‖ = 1 := hsn _ hhalf (by norm_num)
  have hder : deriv (fun x => value (g1 x)) 0 = deriv (fun x => value (g2 x)) 0 * lam := by
    have hev : (fun x => value (g1 x)) =ᶠ[𝓝 0] (fun x => value (g2 x)) ∘ (fun x => lam * x) := by
      filter_upwards [isOpen_ball.mem_nhds h0] with x hx
      simp only [Function.comp_apply, ← hlin x hx, he x hx]
    have hd2 : DifferentiableAt ℂ (fun x => value (g2 x)) (lam * 0) := by
      rw [mul_zero]
      exact d2 0 h0 (by rw [z2]; exact pt_ne_pole 0)
    have hl : HasDerivAt (fun x : ℂ => lam * x) lam 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul lam
    rw [hev.deriv_eq, deriv_comp 0 hd2 hl.differentiableAt, hl.deriv, mul_zero]
  have hlam2 : lam = 1 := by
    set a := deriv (fun x => value (g1 x)) 0 with ha
    set b := deriv (fun x => value (g2 x)) 0 with hb
    have hab : ‖a‖ = ‖b‖ := by rw [hder, norm_mul, hlam1, mul_one]
    have hpos : ∀ c : ℂ, 0 < c.re → c.im = 0 → (‖c‖ : ℂ) = c := by
      intro c hc hc'
      have hcc : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [hc'])
      rw [hcc, Complex.norm_real, Real.norm_of_nonneg hc.le]
    have e : a = b := by rw [← hpos a p1.1 p1.2, ← hpos b p2.1 p2.2, hab]
    have hb0 : b ≠ 0 := by
      intro h
      have := p2.1
      rw [h] at this
      exact lt_irrefl _ this
    rw [e] at hder
    exact mul_left_cancel₀ hb0 (hder.symm.trans (mul_one b).symm)
  intro x hx
  rw [← he x hx, hlin x hx, hlam2, one_mul]

def closedRing (M : ℝ) : Set ℂ := {x | Real.exp (-M) ≤ ‖x‖ ∧ ‖x‖ ≤ 1}

theorem isOpen_ring (M : ℝ) : IsOpen (AnnularCut.ring M) :=
  (isOpen_lt continuous_const continuous_norm).and (isOpen_lt continuous_norm continuous_const)

theorem closure_ring {M : ℝ} (hM : 0 < M) : closure (AnnularCut.ring M) = closedRing M := by
  have hρ : Real.exp (-M) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  refine Subset.antisymm (closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).and
      (isClosed_le continuous_norm continuous_const))) fun x hx => ?_
  have hx0 : 0 < ‖x‖ := (Real.exp_pos _).trans_le hx.1
  set u : ℂ := (‖x‖⁻¹ : ℝ) • x with hu
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
  have hxu : x = (‖x‖ : ℝ) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
  have hc : Continuous fun r : ℝ => r • u := continuous_id.smul continuous_const
  have h := map_mem_closure (f := fun r : ℝ => r • u) (s := Ioo (Real.exp (-M)) 1)
    (t := AnnularCut.ring M) (x := ‖x‖) hc (by rw [closure_Ioo hρ.ne]; exact hx) fun r hr => by
      have hr0 : 0 ≤ r := (Real.exp_pos _).le.trans hr.1.le
      change Real.exp (-M) < ‖r • u‖ ∧ ‖r • u‖ < 1
      rw [norm_smul, hun, mul_one, Real.norm_of_nonneg hr0]
      exact hr
  exact (congrArg (· ∈ closure (AnnularCut.ring M)) hxu).mpr h

theorem exp_image_strip (M : ℝ) :
    Complex.exp '' {w : ℂ | w.re ∈ Ioo (-M) 0} = AnnularCut.ring M := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    change Real.exp (-M) < ‖Complex.exp w‖ ∧ ‖Complex.exp w‖ < 1
    rw [Complex.norm_exp]
    exact ⟨Real.exp_lt_exp.2 hw.1, Real.exp_lt_one_iff.2 hw.2⟩
  · intro hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hz.1)
    refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
    change (Complex.log z).re ∈ Ioo (-M) 0
    rw [Complex.log_re]
    refine ⟨?_, Real.log_neg (norm_pos_iff.2 hz0) hz.2⟩
    have := Real.log_lt_log (Real.exp_pos _) hz.1
    rwa [Real.log_exp] at this

theorem isConnected_ring {M : ℝ} (hM : 0 < M) : IsConnected (AnnularCut.ring M) := by
  rw [← exp_image_strip]
  refine IsConnected.image ?_ _ Complex.continuous_exp.continuousOn
  have hc : Convex ℝ {w : ℂ | w.re ∈ Ioo (-M) 0} :=
    (convex_Ioo (-M) 0).linear_preimage Complex.reLm
  refine hc.isConnected ⟨((-M / 2 : ℝ) : ℂ), ?_⟩
  change ((-M / 2 : ℝ) : ℂ).re ∈ Ioo (-M) 0
  rw [Complex.ofReal_re]
  constructor <;> linarith

/-- The data of a conformal map of the ring onto `Ω`, up to the closed ring. -/
structure RingMap (M : ℝ) (Ω : Set Sph) (g : ℂ → Sph) : Prop where
  cont : ContinuousOn g (closedRing M)
  bij : BijOn g (AnnularCut.ring M) Ω
  hol : Hol g (AnnularCut.ring M)
  bd : ∀ x ∈ closedRing M, x ∉ AnnularCut.ring M → g x ∉ Ω

theorem ring_unique {M : ℝ} (hM : 0 < M) {Ω1 Ω2 : Set Sph} (h1 : IsOpen Ω1) (h2 : IsOpen Ω2)
    (h21 : Ω2ᶜ ⊆ Ω1) (hpole : pole ∉ Ω1 ∩ Ω2) (hne : (closure (Ω1 ∩ Ω2) ∩ Ω2ᶜ).Nonempty)
    {g1 g2 : ℂ → Sph} (r1 : RingMap M (Ω1 ∩ Ω2) g1) (r2 : RingMap M (Ω1 ∩ Ω2) g2)
    {y1 : Sph} (hy1 : y1 ∉ Ω1) (e1 : g1 1 = y1) (e2 : g2 1 = y1) {κ : Sph → ℂ}
    (n1 : Tendsto (fun x => κ (g1 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (n2 : Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] 1) (𝓝 1))
    (fits : ∀ y ∈ Ioo 0 fullTurn, ∃ a ∈ Ioo 0 fullTurn,
      Tendsto (fun x => κ (g2 x)) (𝓝[AnnularCut.ring M] (cis y)) (𝓝 (cis a))) :
    EqOn g1 g2 (closedRing M) := by
  set V := AnnularCut.ring M with hVdef
  set ρ := Real.exp (-M) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM)
  have hVo : IsOpen V := isOpen_ring M
  have hcl : closure V = closedRing M := closure_ring hM
  have hK : IsCompact (closedRing M) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (hcl ▸ isClosed_closure)
      fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hsph : ∀ s : ℝ, s = 1 ∨ s = ρ → sphere (0 : ℂ) s ⊆ closedRing M ∧
      Disjoint (sphere (0 : ℂ) s) V := by
    intro s hs
    constructor
    · intro x hx
      rw [mem_sphere_zero_iff_norm] at hx
      change ρ ≤ ‖x‖ ∧ ‖x‖ ≤ 1
      rcases hs with h | h <;> rw [hx, h]
      · exact ⟨hρ1.le, le_rfl⟩
      · exact ⟨le_rfl, hρ1.le⟩
    · refine disjoint_left.2 fun x hx hxV => ?_
      rw [mem_sphere_zero_iff_norm] at hx
      have h' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hxV
      rcases hs with h | h <;> rw [hx, h] at h'
      · exact lt_irrefl _ h'.2
      · exact lt_irrefl _ h'.1
  have hbcl : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ closedRing M,
      g x ∈ closure (Ω1 ∩ Ω2) := by
    intro g r x hx
    have h := (r.cont x hx).mono (show V ⊆ closedRing M from hcl ▸ subset_closure)
    exact h.mem_closure (hcl ▸ hx) r.bij.mapsTo
  have hcirc : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → g 1 = y1 →
      (∀ x, ‖x‖ = 1 → g x ∉ Ω1) ∧ (∀ x, ‖x‖ = ρ → g x ∉ Ω2) := by
    intro g r e
    have hpre : ∀ s : ℝ, s = 1 ∨ s = ρ → (∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω1) ∨
        ∀ x ∈ sphere (0 : ℂ) s, g x ∉ Ω2 := by
      intro s hs
      by_contra h
      rw [not_or] at h
      obtain ⟨ha, hb⟩ := h
      push Not at ha hb
      obtain ⟨a, ha, ha1⟩ := ha
      obtain ⟨b, hb, hb2⟩ := hb
      have hs0 : 0 ≤ s := by rcases hs with h | h <;> rw [h]; exacts [zero_le_one, hρ0.le]
      have hconn : IsPreconnected (g '' sphere (0 : ℂ) s) :=
        ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 hs0).isPreconnected).image
          _ (r.cont.mono (hsph s hs).1)
      obtain ⟨y, ⟨x, hx, rfl⟩, hy1', hy2'⟩ := hconn Ω1 Ω2 h1 h2
        (fun y _ => by
          by_cases h : y ∈ Ω2
          · exact Or.inr h
          · exact Or.inl (h21 h))
        ⟨g a, ⟨a, ha, rfl⟩, ha1⟩ ⟨g b, ⟨b, hb, rfl⟩, hb2⟩
      exact r.bd x ((hsph s hs).1 hx) (disjoint_left.1 (hsph s hs).2 hx) ⟨hy1', hy2'⟩
    have hy2 : y1 ∈ Ω2 := by
      by_contra h
      exact hy1 (h21 h)
    have h1s : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    have hout : ∀ x ∈ sphere (0 : ℂ) 1, g x ∉ Ω1 := by
      rcases hpre 1 (Or.inl rfl) with h | h
      · exact h
      · exact absurd (e ▸ hy2) (h 1 h1s)
    refine ⟨fun x hx => hout x (mem_sphere_zero_iff_norm.2 hx), fun x hx => ?_⟩
    rcases hpre ρ (Or.inr rfl) with h | h
    swap
    · exact h x (mem_sphere_zero_iff_norm.2 hx)
    exfalso
    obtain ⟨y, hy, hy2'⟩ := hne
    have hyK : y ∈ g '' closedRing M := by
      have hcpt := (hK.image_of_continuousOn r.cont).isClosed
      refine closure_minimal (fun w hw => ?_) hcpt hy
      obtain ⟨z, hz, rfl⟩ := r.bij.surjOn hw
      exact ⟨z, hcl ▸ subset_closure hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hyK
    have hzV : z ∉ V := fun h => hy2' (r.bij.mapsTo h).2
    have hz' : ‖z‖ = 1 ∨ ‖z‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hzV ⟨lt_of_le_of_ne hz.1 (Ne.symm hc.2), lt_of_le_of_ne hz.2 hc.1⟩
    have : g z ∉ Ω1 := by
      rcases hz' with h' | h'
      · exact hout z (mem_sphere_zero_iff_norm.2 h')
      · exact h z (mem_sphere_zero_iff_norm.2 h')
    exact this (h21 hy2')
  have c1 := hcirc r1 e1
  have c2 := hcirc r2 e2
  have hnp : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g → ∀ x ∈ V, g x ≠ pole :=
    fun r x hx h => hpole (h ▸ r.bij.mapsTo hx)
  have hdv : ∀ {g : ℂ → Sph}, RingMap M (Ω1 ∩ Ω2) g →
      DifferentiableOn ℂ (fun x => value (g x)) V := fun r x hx =>
    (r.hol x hx (hnp r x hx)).differentiableWithinAt
  have hbv : InjOn (fun x => value (g2 x)) V := fun x hx y hy e => by
    refine r2.bij.injOn hx hy ?_
    have e' : value (g2 x) = value (g2 y) := e
    rw [← pt_value (hnp r2 x hx), ← pt_value (hnp r2 y hy), e']
  set E := QuantumZipper.CA.univalentOPH hVo (hdv r2) hbv with hE
  have himg : ∀ x ∈ V, value (g1 x) ∈ (fun x => value (g2 x)) '' V := by
    intro x hx
    obtain ⟨y, hy, e⟩ := r2.bij.surjOn (r1.bij.mapsTo hx)
    exact ⟨y, hy, by simp only [e]⟩
  set h : ℂ → ℂ := fun x => E.symm (value (g1 x)) with hh
  have hm : ∀ x ∈ V, h x ∈ V := fun x hx => E.map_target (himg x hx)
  have he : ∀ x ∈ V, g2 (h x) = g1 x := by
    intro x hx
    have h5 := QuantumZipper.CA.univalentOPH_apply_symm_apply hVo (hdv r2) hbv (himg x hx)
    have e' : value (g2 (h x)) = value (g1 x) := h5
    rw [← pt_value (hnp r2 _ (hm x hx)), ← pt_value (hnp r1 x hx), e']
  have hhd : DifferentiableOn ℂ h V :=
    (QuantumZipper.CA.differentiableOn_univalentOPH_symm hVo (hdv r2) hbv).comp (hdv r1) himg
  have hbdry : ∀ x0 : ℂ, ∀ s : ℝ, (‖x0‖ = s ∧ (s = 1 ∨ s = ρ)) →
      Tendsto (fun x => ‖h x‖) (𝓝[V] x0) (𝓝 s) := by
    rintro x0 s ⟨hx0, hs⟩
    have hx0K : x0 ∈ closedRing M := (hsph s hs).1 (mem_sphere_zero_iff_norm.2 hx0)
    refine (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
    have hFV : ∀ᶠ x in (F : Filter ℂ), x ∈ V := hF self_mem_nhdsWithin
    have hmapK : ((F.map h : Ultrafilter ℂ) : Filter ℂ) ≤ 𝓟 (closedRing M) := by
      refine le_principal_iff.2 ?_
      change ∀ᶠ x in (F : Filter ℂ), h x ∈ closedRing M
      filter_upwards [hFV] with x hx
      exact hcl ▸ subset_closure (hm x hx)
    obtain ⟨x', hx'K, hx'⟩ := hK.ultrafilter_le_nhds (F.map h) hmapK
    have hFx : Tendsto h (F : Filter ℂ) (𝓝[closedRing M] x') :=
      tendsto_nhdsWithin_iff.2 ⟨hx', hFV.mono fun x hx => hcl ▸ subset_closure (hm x hx)⟩
    have hA : Tendsto (fun x => g2 (h x)) (F : Filter ℂ) (𝓝 (g2 x')) := Filter.Tendsto.comp
      (show Tendsto g2 (𝓝[closedRing M] x') (𝓝 (g2 x')) from r2.cont x' hx'K) hFx
    have hB : Tendsto g1 (F : Filter ℂ) (𝓝 (g1 x0)) :=
      (r1.cont x0 hx0K).mono_left (hF.trans (nhdsWithin_mono _
        (show V ⊆ closedRing M from hcl ▸ subset_closure)))
    have heq : g2 x' = g1 x0 :=
      tendsto_nhds_unique_of_eventuallyEq hA hB (hFV.mono fun x hx => he x hx)
    have hx0Ω : g1 x0 ∉ Ω1 ∩ Ω2 :=
      r1.bd x0 hx0K (disjoint_left.1 (hsph s hs).2 (mem_sphere_zero_iff_norm.2 hx0))
    have hx'V : x' ∉ V := fun h => hx0Ω (heq ▸ r2.bij.mapsTo h)
    have hx'n : ‖x'‖ = 1 ∨ ‖x'‖ = ρ := by
      by_contra hc
      rw [not_or] at hc
      exact hx'V ⟨lt_of_le_of_ne hx'K.1 (Ne.symm hc.2), lt_of_le_of_ne hx'K.2 hc.1⟩
    have hs' : ‖x'‖ = s := by
      rcases hs with rfl | rfl
      · rcases hx'n with h | h
        · exact h
        · have a1 : g1 x0 ∉ Ω1 := c1.1 x0 hx0
          have a2 : g2 x' ∉ Ω2 := c2.2 x' h
          rw [heq] at a2
          exact absurd (h21 a2) a1
      · rcases hx'n with h | h
        · have a1 : g1 x0 ∉ Ω2 := c1.2 x0 hx0
          have a2 : g2 x' ∉ Ω1 := c2.1 x' h
          rw [heq] at a2
          exact absurd (h21 a1) a2
        · exact h
    exact hs' ▸ Filter.Tendsto.norm (show Tendsto h (F : Filter ℂ) (𝓝 x') from hx')
  -- the quotient `h x / x` has modulus one
  have hV0 : ∀ x ∈ V, x ≠ 0 := fun x hx => norm_pos_iff.1 (hρ0.trans hx.1)
  have hVc : IsPreconnected V := (isConnected_ring hM).isPreconnected
  have hmaxm : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q V →
      (∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1)) →
      ∀ x ∈ V, ‖q x‖ ≤ 1 := by
    intro q hq hlim x hx
    classical
    set N : ℂ → ℝ := fun x => if x ∈ V then ‖q x‖ else 1 with hN
    have hNc : ContinuousOn N (closedRing M) := by
      intro x0 hx0
      by_cases h : x0 ∈ V
      · have : N =ᶠ[𝓝 x0] fun x => ‖q x‖ := by
          filter_upwards [hVo.mem_nhds h] with y hy
          simp only [hN, if_pos hy]
        exact ((hq.differentiableAt (hVo.mem_nhds h)).continuousAt.norm.congr
          this.symm).continuousWithinAt
      · have hNx : N x0 = 1 := by simp only [hN, if_neg h]
        refine ContinuousWithinAt.mono (t := V ∪ Vᶜ) ?_ (by rw [union_compl_self]; exact subset_univ _)
        refine ContinuousWithinAt.union ?_ ?_
        · change Tendsto N (𝓝[V] x0) (𝓝 (N x0))
          rw [hNx]
          refine (hlim x0 hx0 h).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp only [hN, if_pos hy]
        · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun y hy => ?_) hNx
          exact if_neg hy
    obtain ⟨m, hmK, hmax⟩ := hK.exists_isMaxOn ⟨x, hcl ▸ subset_closure hx⟩ hNc
    have hNm : N m ≤ 1 := by
      by_contra hgt
      rw [not_le] at hgt
      have hmV : m ∈ V := by
        by_contra h
        simp only [hN, if_neg h] at hgt
        exact lt_irrefl _ hgt
      have hmq : IsMaxOn (norm ∘ q) V m := by
        intro y hy
        have h6 : N y ≤ N m := hmax (show y ∈ closedRing M from hcl ▸ subset_closure hy)
        simp only [hN, if_pos hy, if_pos hmV] at h6
        exact h6
      have hcst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hq hmV hmq
      have h1K : (1 : ℂ) ∈ closedRing M := by
        change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
        rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
      have h1V : (1 : ℂ) ∉ V := fun h => by
        have h' : ‖(1 : ℂ)‖ < 1 := h.2
        rw [norm_one] at h'
        exact lt_irrefl _ h'
      have : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
      have hc' : Tendsto (fun y => ‖q y‖) (𝓝[V] (1 : ℂ)) (𝓝 ‖q m‖) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [hcst hy]; rfl
      have := tendsto_nhds_unique hc' (hlim 1 h1K h1V)
      simp only [hN, if_pos hmV, this] at hgt
      exact lt_irrefl _ hgt
    have := hmax (show x ∈ closedRing M from hcl ▸ subset_closure hx)
    have h5 : N x ≤ N m := this
    simp only [hN, if_pos hx] at h5
    exact h5.trans (by simpa only [hN] using hNm)
  have hbn : ∀ x0 ∈ closedRing M, x0 ∉ V → ‖x0‖ = 1 ∨ ‖x0‖ = ρ := by
    intro x0 hx0 h
    by_contra hc
    rw [not_or] at hc
    exact h ⟨lt_of_le_of_ne hx0.1 (Ne.symm hc.2), lt_of_le_of_ne hx0.2 hc.1⟩
  set q : ℂ → ℂ := fun x => h x / x with hq
  have hqd : DifferentiableOn ℂ q V := hhd.div differentiableOn_id hV0
  have hqd' : DifferentiableOn ℂ (fun x => x / h x) V :=
    differentiableOn_id.div hhd fun x hx => hV0 _ (hm x hx)
  have hlimq : ∀ x0 ∈ closedRing M, x0 ∉ V → Tendsto (fun x => ‖q x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have hs0 : ‖x0‖ ≠ 0 := (hρ0.trans_le hx0.1).ne'
    have h5 := (hbdry x0 ‖x0‖ ⟨rfl, hbn x0 hx0 hxV⟩).div
      (continuous_norm.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto (fun x : ℂ => ‖x‖)
        (𝓝[V] x0) (𝓝 ‖x0‖)) hs0
    rw [div_self hs0] at h5
    exact h5.congr fun x => (norm_div _ _).symm
  have hlimq' : ∀ x0 ∈ closedRing M, x0 ∉ V →
      Tendsto (fun x => ‖x / h x‖) (𝓝[V] x0) (𝓝 1) := by
    intro x0 hx0 hxV
    have h5 := (hlimq x0 hx0 hxV).inv₀ one_ne_zero
    rw [inv_one] at h5
    refine h5.congr fun x => ?_
    rw [hq, ← norm_inv, inv_div]
  have hq1 : ∀ x ∈ V, ‖q x‖ = 1 := by
    intro x hx
    have a := hmaxm q hqd hlimq x hx
    have b := hmaxm _ hqd' hlimq' x hx
    refine le_antisymm a ?_
    have hpos : 0 < ‖q x‖ :=
      norm_pos_iff.2 (div_ne_zero (hV0 _ (hm x hx)) (hV0 x hx))
    have : ‖x / h x‖ = ‖q x‖⁻¹ := by rw [hq, ← norm_inv, inv_div]
    rw [this] at b
    exact (inv_le_one₀ hpos).1 b
  obtain ⟨x1, hx1⟩ := (isConnected_ring hM).nonempty
  have hqc := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hVc hVo hqd hx1
    (fun y hy => by
      change ‖q y‖ ≤ ‖q x1‖
      rw [hq1 y hy, hq1 x1 hx1])
  set lam : ℂ := q x1 with hlam
  have hlam1 : ‖lam‖ = 1 := hq1 x1 hx1
  have hlin : ∀ x ∈ V, g1 x = g2 (lam * x) := by
    intro x hx
    have h5 : q x = lam := hqc hx
    rw [← he x hx, ← h5, hq]
    simp only [div_mul_cancel₀ _ (hV0 x hx)]
  have h1K : (1 : ℂ) ∈ closedRing M := by
    change ρ ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 1
    rw [norm_one]; exact ⟨hρ1.le, le_rfl⟩
  have hne1 : NeBot (𝓝[V] (1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ h1K)
  have hlam2 : lam = 1 := by
    by_contra hl
    have hcis : cis (Complex.arg lam) = lam := by
      have := Complex.norm_mul_exp_arg_mul_I lam
      rwa [hlam1, Complex.ofReal_one, one_mul] at this
    have harg : Complex.arg lam ≠ 0 := fun h => hl (by
      rw [← hcis, h]; simp [cis])
    obtain ⟨y, hy, hyl⟩ : ∃ y ∈ Ioo 0 fullTurn, cis y = lam := by
      rcases lt_or_gt_of_ne harg with h | h
      · refine ⟨Complex.arg lam + 2 * π, ⟨?_, ?_⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg lam, Real.pi_pos]
        · unfold fullTurn; linarith
        · refine Eq.trans ?_ hcis
          unfold cis
          rw [Complex.ofReal_add, add_mul, Complex.exp_add]
          push_cast
          rw [Complex.exp_two_pi_mul_I, mul_one]
      · exact ⟨Complex.arg lam, ⟨h, lt_of_le_of_lt (Complex.arg_le_pi lam)
          (by unfold fullTurn; linarith [Real.pi_pos])⟩, hcis⟩
    obtain ⟨a, ha, hlim⟩ := fits y hy
    rw [hyl] at hlim
    have hmul : Tendsto (fun x => lam * x) (𝓝[V] 1) (𝓝[V] lam) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x => lam * x) (𝓝 1) (𝓝 (lam * 1)) :=
          (continuous_const.mul continuous_id).tendsto 1
        rw [mul_one] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : ρ < ‖x‖ ∧ ‖x‖ < 1 := hx
        change ρ < ‖lam * x‖ ∧ ‖lam * x‖ < 1
        rwa [norm_mul, hlam1, one_mul]
    have h5 : Tendsto (fun x => κ (g1 x)) (𝓝[V] 1) (𝓝 (cis a)) := by
      refine (hlim.comp hmul).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [Function.comp_apply, hlin x hx]
    have h6 : cis a = 1 := tendsto_nhds_unique h5 n1
    unfold cis at h6
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h6
    have h7 : a = n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    have ha1 : (0 : ℝ) < n * (2 * π) := h7 ▸ ha.1
    have ha2 : (n : ℝ) * (2 * π) < 2 * π := h7 ▸ ha.2
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have n1' : (0 : ℝ) < n := pos_of_mul_pos_left ha1 hπ.le
    have n2' : (n : ℝ) < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) hπ.le
      rw [one_mul] at this
      linarith
    have m1 : (0 : ℤ) < n := by exact_mod_cast n1'
    have m2 : n < 1 := by exact_mod_cast n2'
    omega
  have heq : EqOn g1 g2 V := fun x hx => by rw [hlin x hx, hlam2, one_mul]
  exact heq.of_subset_closure r1.cont r2.cont (hcl ▸ subset_closure) (hcl ▸ Subset.rfl)

/-! ### Components that move with a compact set -/

theorem isOpen_comp_compl {P : Type*} [TopologicalSpace P] (S : P → Set Sph)
    (hSc : ∀ p, IsClosed (S p)) (hS : ∀ K : Set Sph, IsCompact K → IsOpen {p | Disjoint K (S p)})
    (z0 : Sph) : IsOpen {q : P × Sph | q.2 ∈ connectedComponentIn (S q.1)ᶜ z0} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨p, y⟩ (hy : y ∈ connectedComponentIn (S p)ᶜ z0)
  set C := connectedComponentIn (S p)ᶜ z0 with hC
  have hCo : IsOpen C := (hSc p).isOpen_compl.connectedComponentIn
  have hz0S : z0 ∈ (S p)ᶜ := by
    by_contra h
    rw [hC, connectedComponentIn_eq_empty h] at hy
    exact hy
  have hz0 : z0 ∈ C := mem_connectedComponentIn hz0S
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hnb : ∀ y ∈ C, ∃ V : Set Sph, IsOpen V ∧ y ∈ V ∧ IsPreconnected (closure V) ∧
      closure V ⊆ C := by
    intro y hy
    obtain ⟨t, ht, htc, htC⟩ := exists_mem_nhds_isClosed_subset (hCo.mem_nhds hy)
    have hyt : y ∈ interior t := mem_interior_iff_mem_nhds.2 ht
    refine ⟨connectedComponentIn (interior t) y, isOpen_interior.connectedComponentIn,
      mem_connectedComponentIn hyt, isPreconnected_connectedComponentIn.closure, ?_⟩
    exact (closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) htc).trans htC
  set A := {y : Sph | ∃ K : Set Sph, IsCompact K ∧ IsPreconnected K ∧ K ⊆ C ∧ z0 ∈ K ∧ K ∈ 𝓝 y}
    with hA
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro a ⟨K, h1, h2, h3, h4, h5⟩
    filter_upwards [eventually_mem_nhds_iff.2 h5] with b hb
    exact ⟨K, h1, h2, h3, h4, hb⟩
  have h0A : z0 ∈ A := by
    obtain ⟨V, hVo, hyV, hVp, hVC⟩ := hnb z0 hz0
    exact ⟨closure V, isClosed_closure.isCompact, hVp, hVC, subset_closure hyV,
      mem_of_superset (hVo.mem_nhds hyV) subset_closure⟩
  have hCA : C ⊆ A := by
    refine hCp.subset_of_closure_inter_subset hAo ⟨z0, hz0, h0A⟩ ?_
    rintro a ⟨haA, haC⟩
    obtain ⟨V, hVo, haV, hVp, hVC⟩ := hnb a haC
    obtain ⟨b, hbV, K, h1, h2, h3, h4, h5⟩ := mem_closure_iff.1 haA V hVo haV
    refine ⟨K ∪ closure V, h1.union isClosed_closure.isCompact,
      h2.union b (mem_of_mem_nhds h5) (subset_closure hbV) hVp, union_subset h3 hVC, Or.inl h4,
      mem_of_superset (hVo.mem_nhds haV) (subset_closure.trans subset_union_right)⟩
  obtain ⟨K, h1, h2, h3, h4, h5⟩ := hCA hy
  have hd : Disjoint K (S p) :=
    disjoint_left.2 fun a ha => connectedComponentIn_subset _ _ (h3 ha)
  refine mem_of_superset (prod_mem_nhds ((hS K h1).mem_nhds hd) h5) ?_
  rintro ⟨p', y'⟩ ⟨hp', hy'⟩
  exact h2.subset_connectedComponentIn h4 (fun a ha => disjoint_left.1 hp' ha) hy'

theorem isOpen_range_disjoint {K : Set Sph} (hK : IsCompact K) :
    IsOpen {p : RawCurve | Disjoint K (range p)} := by
  have h : {p : RawCurve | Disjoint K (range p)} = {p : RawCurve | MapsTo p univ Kᶜ} := by
    ext p
    constructor
    · intro h u _ hu
      exact disjoint_left.1 h hu ⟨u, rfl⟩
    · intro h
      refine disjoint_left.2 fun a ha => ?_
      rintro ⟨u, rfl⟩
      exact h (mem_univ u) ha
  rw [h]
  exact ContinuousMap.isOpen_setOf_mapsTo isCompact_univ hK.isClosed.isOpen_compl

theorem isClosed_range_raw (p : RawCurve) : IsClosed (range p) :=
  (isCompact_range p.continuous).isClosed

/-! ### The trace of a curve given by a path -/

theorem range_subset_of_cost {f g : RawCurve} (h : matchCost f g = 0) : range f ⊆ range g := by
  letI := CurveBorel.sphMetric
  rintro _ ⟨u, rfl⟩
  rw [← (isClosed_range_raw g).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (f := f) (g := g) (r := ε) (by rw [h]; exact hε)
  exact ⟨g (e u), ⟨e u, rfl⟩, ((CurveBorel.dist_le_sdist _ _).trans
    (CurveBorel.le_mc f g e u)).trans_lt he⟩

theorem trace_ofRaw (p : RawCurve) : (Curve.ofRaw p).trace = range p := by
  set c := Curve.ofRaw p with hc
  have h1 : c.trace = range c.rep := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, (IGBlueprint.Lib.N17_2Chart.run_coe c ⟨u, hu⟩).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact IGBlueprint.Lib.N17_2Chart.rep_mem_trace c u
  have h2 : Curve.ofRaw c.rep = Curve.ofRaw p := IGBlueprint.Lib.N17_2Chart.ofRaw_rep c
  rw [h1]
  exact Subset.antisymm
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2)))
    (range_subset_of_cost (CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h2.symm)))

theorem finish_mem_trace (c : Curve) : c.finish ∈ c.trace :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-! ### The path of a ray up to a time -/

theorem continuous_stubFun {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    Continuous fun u : ℝ => if u ≤ 0 then (0 : ℂ) else η (T + Real.log u) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  rcases lt_trichotomy u 0 with hu | hu | hu
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds hu] with v (hv : v < 0)
    rw [if_pos hv.le]
  · subst hu
    rw [ContinuousAt, if_pos le_rfl, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 h0 ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (N - T))] with v hv
    split_ifs with h
    · simpa using hε
    · have hv0 : 0 < v := not_le.1 h
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hv0.le] at hv
      have := (Real.log_lt_iff_lt_exp hv0).2 hv
      exact hN _ (by linarith)
  · have h : ContinuousAt (fun v : ℝ => η (T + Real.log v)) u :=
      hη.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log hu.ne'))
    refine h.congr ?_
    filter_upwards [Ioi_mem_nhds hu] with v (hv : 0 < v)
    rw [if_neg (not_le.2 hv)]

noncomputable def stubPath (η : ℝ → ℂ) (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    RawCurve :=
  ⟨fun u => pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)),
    isOpenEmbedding_pt.continuous.comp
      ((continuous_stubFun hη h0 T).comp continuous_subtype_val)⟩

theorem stubPath_apply {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ)
    (u : unitInterval) : stubPath η hη h0 T u =
      if (u : ℝ) ≤ 0 then pt 0 else pt (η (T + Real.log u)) := by
  change pt (if (u : ℝ) ≤ 0 then 0 else η (T + Real.log u)) = _
  split_ifs <;> rfl

theorem range_stubPath {η : ℝ → ℂ} (hη : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (T : ℝ) :
    range (stubPath η hη h0 T) = pt '' insert 0 (η '' Iic T) := by
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    rw [stubPath_apply]
    split_ifs with h
    · exact ⟨0, mem_insert _ _, rfl⟩
    · refine ⟨_, mem_insert_of_mem _ ⟨T + Real.log u, ?_, rfl⟩, rfl⟩
      have := Real.log_nonpos (not_le.1 h).le u.2.2
      exact mem_Iic.2 (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_insert_iff.1 hz with rfl | ⟨s, hs, rfl⟩
    · refine ⟨0, ?_⟩
      rw [stubPath_apply, if_pos (le_of_eq (by rfl))]
    · have hu : Real.exp (s - T) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := mem_Iic.1 hs; linarith)⟩
      refine ⟨⟨_, hu⟩, ?_⟩
      rw [stubPath_apply]
      change (if Real.exp (s - T) ≤ 0 then pt 0 else pt (η (T + Real.log (Real.exp (s - T))))) = _
      rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem prefixTo_eq_ofRaw {e : PlaneRay} (hη : Continuous e.η) (h0 : Tendsto e.η atBot (𝓝 0))
    (T : ℝ) : e.prefixTo T = Curve.ofRaw (stubPath e.η hη h0 T) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => stubPath_apply hη h0 T u

/-! ### Limits along an open set, through a dense sequence -/

theorem tendsto_inverse_iff {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) {S : Set ℂ}
    (hS : IsOpen S) {F : ℂ → Sph} (hF : ContinuousOn F S) (hm : MapsTo F S U) (zs c : ℂ)
    {d : ℕ → ℂ} (hd : DenseRange d) :
    Tendsto (fun x => value (InverseOn f disc (F x))) (𝓝[S] zs) (𝓝 c) ↔
      ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ S → dist (d n) zs < 1 / (k + 1) →
        ∃ w ∈ closedBall (0 : ℂ) 1, dist w c ≤ 1 / (m + 1) ∧ f (pt w) = F (d n) := by
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  obtain ⟨hc, hbij, -, hbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  rw [hcl] at hc hbd
  have hinv : ∀ x ∈ S, ∃ w ∈ ball (0 : ℂ) 1, f (pt w) = F x ∧
      value (InverseOn f disc (F x)) = w := by
    intro x hx
    obtain ⟨w, hw, hfw⟩ := hbij.surjOn (hm hx)
    have hex : ∃ y, y ∈ disc ∧ f y = F x := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
    obtain ⟨w', hw', he⟩ := h1
    refine ⟨w', hw', ?_, ?_⟩
    · rw [he]; exact h2
    · unfold InverseOn
      rw [← he]; rfl
  constructor
  · intro h m
    have hm' : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h _ hm'
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv _ hn
    have := hδ' hn (hdist.trans hk)
    rw [hv] at this
    exact ⟨w, ball_subset_closedBall hw, this.le, hfw⟩
  · intro h
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hk⟩ := h m
    refine ⟨1 / (k + 1), by positivity, fun x hx hdist => ?_⟩
    obtain ⟨w, hw, hfw, hv⟩ := hinv x hx
    rw [hv]
    set C := (fun w => f (pt w)) '' (closedBall c (1 / (m + 1)) ∩ closedBall 0 1) with hC
    have hCc : IsClosed C :=
      (((isCompact_closedBall _ _).inter_left isClosed_closedBall).image_of_continuousOn
        (hc.mono inter_subset_right)).isClosed
    have hFx : F x ∈ C := by
      set T := S ∩ ball zs (1 / (k + 1)) with hT
      have hTo : IsOpen T := hS.inter isOpen_ball
      have hxT : x ∈ T := ⟨hx, hdist⟩
      have hxc : x ∈ closure (T ∩ range d) := hd.open_subset_closure_inter hTo hxT
      have : NeBot (𝓝[T ∩ range d] x) := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have ht : Tendsto F (𝓝[T ∩ range d] x) (𝓝 (F x)) :=
        ((hF.continuousAt (hS.mem_nhds hx)).tendsto).mono_left nhdsWithin_le_nhds
      refine hCc.mem_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨⟨hyS, hyb⟩, n, rfl⟩ := hy
      obtain ⟨w', hw', hdw, hfw'⟩ := hk n hyS hyb
      exact ⟨w', ⟨hdw, hw'⟩, hfw'⟩
    obtain ⟨w', ⟨hw'1, hw'2⟩, hfw'⟩ := hFx
    have hw'b : w' ∈ ball (0 : ℂ) 1 := by
      by_contra hn
      refine hbd w' hw'2 hn ?_
      rw [show f (pt w') = F x from hfw']
      exact hm hx
    have : w' = w := hbij.injOn hw'b hw (hfw'.trans hfw.symm)
    rw [this] at hw'1
    exact (mem_closedBall.1 hw'1).trans_lt hm'

/-! ### Derivatives at the centre as circle integrals -/

theorem value_invert (p : Sph) : value (invert p) = (value p)⁻¹ := by
  induction p using OnePoint.rec with
  | infty =>
    change (0 : ℂ) = (0 : ℂ)⁻¹
    rw [inv_zero]
  | coe z =>
    change value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    split_ifs with h
    · rw [h, inv_zero]; rfl
    · rfl

noncomputable def circleD (h : ℂ → ℂ) : ℂ :=
  (2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C((0 : ℂ), 1 / 2), ((z - 0) ^ 2)⁻¹ • h z

theorem circleD_congr {h h' : ℂ → ℂ} (he : EqOn h h' (closedBall 0 1)) :
    circleD h = circleD h' := by
  unfold circleD
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun z hz => ?_
  have hz' : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_sphere] at hz
    rw [mem_closedBall, hz]; norm_num
  simp only [he hz']

theorem circleD_eq_deriv {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1)) :
    circleD h = deriv h 0 :=
  Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable isOpen_ball
    (closedBall_subset_ball (by norm_num)) hd (mem_ball_self (by norm_num))

theorem circleD_value {f : SphereMap} {U : Set Sph} (hf : Extended f disc U) (hU : pole ∉ U) :
    circleD (fun z => value (f (pt z))) = deriv (localCoord f) 0 := by
  refine circleD_eq_deriv fun z hz => ?_
  have hz' : pt z ∈ disc := mem_image_of_mem pt hz
  refine (hf.1.2.2.2.2 z hz' fun h => hU ?_).differentiableWithinAt
  rw [← h]
  exact hf.1.2.2.1.mapsTo hz'

theorem circleD_invValue {f : SphereMap} {U : Set Sph} (hf : Extended f disc U)
    (h0 : f (pt 0) = pole) (hU : pt 0 ∉ U) :
    circleD (fun z => (value (f (pt z)))⁻¹) = deriv (localCoord (invert ∘ f)) 0 := by
  have he : localCoord (invert ∘ f) = fun z => (value (f (pt z)))⁻¹ := by
    funext z
    exact value_invert _
  rw [he]
  have hb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  obtain ⟨hc, hbij, hh, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hb hf
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine circleD_eq_deriv ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds h0b)).1 ⟨?_, ?_⟩)
  · rintro z ⟨hz, hz0 : z ≠ 0⟩
    have hp : f (pt z) ≠ pole := fun h => hz0 (hbij.injOn hz h0b (h.trans h0.symm))
    have h0' : value (f (pt z)) ≠ 0 := fun h => hU (by
      have := hbij.mapsTo hz
      have e := pt_value hp
      rw [h] at e
      rwa [e])
    exact ((hh z hz hp).inv h0').differentiableWithinAt
  · have hco : ContinuousAt (fun z => f (pt z)) 0 :=
      (hc.mono subset_closure).continuousAt (isOpen_ball.mem_nhds h0b)
    have hne : f (pt 0) ≠ pt 0 := by
      rw [h0]; exact (pt_ne_pole 0).symm
    have := ContinuousAt.comp (f := fun z : ℂ => f (pt z)) (x := (0 : ℂ)) (continuousAt_invValue hne) hco
    exact this.congr (Eventually.of_forall fun z => rfl)

/-! ### The ring and its strip -/

theorem map_strip_nhds (M : ℝ) (w0 : ℂ) :
    map (fun w => Complex.exp (w - M)) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) =
      𝓝[AnnularCut.ring M] (Complex.exp (w0 - M)) := by
  have hpre : (fun w : ℂ => Complex.exp (w - M)) ⁻¹' AnnularCut.ring M =
      {w : ℂ | w.re ∈ Ioo 0 M} := by
    ext w
    change (Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1) ↔
      (0 < w.re ∧ w.re < M)
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp,
      Real.exp_lt_one_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hd : HasStrictDerivAt (fun w : ℂ => Complex.exp (w - M))
      (Complex.exp (w0 - M) * 1) w0 :=
    (Complex.hasStrictDerivAt_exp (w0 - M)).comp w0 ((hasStrictDerivAt_id w0).sub_const _)
  have hm := hd.map_nhds_eq (mul_ne_zero (Complex.exp_ne_zero _) one_ne_zero)
  rw [← hpre, nhdsWithin, nhdsWithin, ← comap_principal, Filter.push_pull, hm]

theorem tendsto_strip_iff (M : ℝ) (w0 : ℂ) {β : Type*} (g : ℂ → β) (l : Filter β) :
    Tendsto (fun w => g (Complex.exp (w - M))) (𝓝[{w : ℂ | w.re ∈ Ioo 0 M}] w0) l ↔
      Tendsto g (𝓝[AnnularCut.ring M] (Complex.exp (w0 - M))) l := by
  rw [← map_strip_nhds M w0, tendsto_map'_iff]
  rfl

theorem isOpen_strip (M : ℝ) : IsOpen {w : ℂ | w.re ∈ Ioo 0 M} :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem exp_strip_mem {M : ℝ} {w : ℂ} (hw : w.re ∈ Ioo 0 M) :
    Complex.exp (w - M) ∈ AnnularCut.ring M := by
  have h1 := hw.1
  have h2 := hw.2
  change Real.exp (-M) < ‖Complex.exp (w - M)‖ ∧ ‖Complex.exp (w - M)‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.exp_lt_exp, Real.exp_lt_one_iff]
  exact ⟨by linarith, by linarith⟩

theorem ringMap_of_extended {M : ℝ} (hM : 0 < M) {Ω : Set Sph} {f : SphereMap}
    (hf : Extended f (pt '' AnnularCut.ring M) Ω) : RingMap M Ω (fun z => f (pt z)) := by
  have hcl := closure_ring hM
  have hb : closure (AnnularCut.ring M) ⊆ closedBall 0 1 := by
    rw [hcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  obtain ⟨hc, hbij, hh, hbd⟩ := ext_facts (isOpen_ring M) hb hf
  rw [hcl] at hc hbd
  exact ⟨hc, hbij, hh, hbd⟩

/-! ### Charts of the closed disc and of the closed ring -/

abbrev K1 : Type := closedBall (0 : ℂ) 1

abbrev K2 : Type := unitInterval × sphere (0 : ℂ) 1

noncomputable def proj (x : ℂ) : K1 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have h : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h.le,
      inv_mul_le_iff₀ h, mul_one]
    exact le_max_right _ _⟩

theorem continuous_proj : Continuous proj := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.max continuous_norm).inv₀ fun x => ?_).smul continuous_id
  exact (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem proj_val {x : ℂ} (h : x ∈ closedBall (0 : ℂ) 1) : (proj x : ℂ) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left (mem_closedBall_zero_iff.1 h), inv_one, one_smul]

theorem proj_coe (w : K1) : proj (w : ℂ) = w := Subtype.ext (proj_val w.2)

noncomputable def dirS (z : ℂ) : sphere (0 : ℂ) 1 :=
  ⟨if z = 0 then 1 else ‖z‖⁻¹ • z, by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h
    · exact norm_one
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

theorem measurable_dirS : Measurable dirS := by
  refine Measurable.subtype_mk ?_
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem continuousOn_dirS : ContinuousOn dirS {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_restrict]
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun z : {z : ℂ | z ≠ 0} => ‖(z : ℂ)‖⁻¹ • (z : ℂ) :=
    ((continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.2 z.2).smul
      continuous_subtype_val
  refine h.congr fun z => ?_
  exact (if_neg z.2).symm

noncomputable def rc (L : ℝ) (z : ℂ) : K2 :=
  (projIcc 0 1 zero_le_one (-Real.log ‖z‖ / Real.exp L), dirS z)

theorem measurable_rc : Measurable fun p : ℝ × ℂ => rc p.1 p.2 := by
  refine Measurable.prodMk ?_ (measurable_dirS.comp measurable_snd)
  refine continuous_projIcc.measurable.comp (Measurable.div ?_ ?_)
  · exact ((Real.measurable_log.comp measurable_snd.norm)).neg
  · exact Real.measurable_exp.comp measurable_fst

theorem continuousOn_rc (L : ℝ) : ContinuousOn (rc L) {z | z ≠ 0} := by
  refine ContinuousOn.prodMk ?_ continuousOn_dirS
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div_const ?_ _)
  exact ((continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz)).neg

theorem continuousOn_rc2 {P : Type*} [TopologicalSpace P] {l : P → ℝ} (hl : Continuous l) :
    ContinuousOn (fun p : P × ℂ => rc (l p.1) p.2) {p | p.2 ≠ 0} := by
  refine ContinuousOn.prodMk ?_
    (continuousOn_dirS.comp continuous_snd.continuousOn fun p hp => hp)
  refine continuous_projIcc.comp_continuousOn (ContinuousOn.div ?_ ?_ fun p _ => ?_)
  · exact ((continuous_snd.norm.continuousOn.log fun p hp => norm_ne_zero_iff.2 hp)).neg
  · exact (Real.continuous_exp.comp (hl.comp continuous_fst)).continuousOn
  · exact (Real.exp_pos _).ne'

noncomputable def ringPt (M : ℝ) (p : K2) : ℂ := Real.exp (-M * (p.1 : ℝ)) • (p.2 : ℂ)

theorem continuous_ringPt (M : ℝ) : Continuous (ringPt M) := by
  unfold ringPt
  fun_prop

theorem ringPt_mem {M : ℝ} (hM : 0 < M) (p : K2) : ringPt M p ∈ closedRing M := by
  have h1 : ‖ringPt M p‖ = Real.exp (-M * (p.1 : ℝ)) := by
    unfold ringPt
    rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  change Real.exp (-M) ≤ ‖ringPt M p‖ ∧ ‖ringPt M p‖ ≤ 1
  rw [h1]
  refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 ?_⟩
  · have := mul_le_mul_of_nonneg_left p.1.2.2 hM.le
    linarith
  · have := mul_nonneg hM.le p.1.2.1
    linarith

theorem ringPt_rc {M : ℝ} (hM : 0 < M) {z : ℂ} (hz : z ∈ closedRing M) :
    ringPt M (rc (Real.log M) z) = z := by
  have hz0 : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz.1
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hlog1 : -M ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le hz0).2 hz.1
  have hlog2 : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hz0.le hz.2
  have hr : -Real.log ‖z‖ / M ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hM.le, (div_le_one hM).2 (by linarith)⟩
  unfold ringPt rc
  dsimp only
  rw [Real.exp_log hM, projIcc_of_mem zero_le_one hr]
  change Real.exp (-M * (-Real.log ‖z‖ / M)) • (if z = 0 then (1 : ℂ) else ‖z‖⁻¹ • z) = z
  rw [if_neg hzne, show -M * (-Real.log ‖z‖ / M) = Real.log ‖z‖ by field_simp,
    Real.exp_log hz0, smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]

theorem isClosed_hit (r : ℝ) :
    IsClosed {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} := by
  have h : IsClosed {q : (C(K1, Sph) × ℂ × Sph) × K1 |
      dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    have h1 : Continuous fun q : (C(K1, Sph) × ℂ × Sph) × K1 => dist (q.2 : ℂ) q.1.2.1 :=
      (continuous_subtype_val.comp continuous_snd).dist
        (continuous_fst.comp (continuous_snd.comp continuous_fst))
    refine IsClosed.inter (isClosed_le h1 continuous_const) (isClosed_eq ?_ ?_)
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  have e : {p : C(K1, Sph) × ℂ × Sph | ∃ w : K1, dist (w : ℂ) p.2.1 ≤ r ∧ p.1 w = p.2.2} =
      Prod.fst '' {q : (C(K1, Sph) × ℂ × Sph) × K1 |
        dist (q.2 : ℂ) q.1.2.1 ≤ r ∧ q.1.1 q.2 = q.1.2.2} := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(p, w), hw, rfl⟩
    · rintro ⟨⟨p', w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

/-! ### The Borel code of the cut condition -/

set_option maxHeartbeats 1000000 in
attribute [local irreducible] rc proj exteriorTipM in
theorem cutBorel : CutBorel := by
  letI := CurveBorel.sphMetric
  haveI := CurveBorel.sph_secondCountable
  haveI : PolishSpace Sph := inferInstance
  haveI : PolishSpace RawCurve := inferInstance
  haveI : PolishSpace C(K1, Sph) := inferInstance
  haveI : PolishSpace C(K2, Sph) := inferInstance
  haveI : PolishSpace C(ℝ, ℂ) := inferInstance
  letI : MeasurableSpace RawCurve := borel _
  haveI : BorelSpace RawCurve := ⟨rfl⟩
  set d : ℕ → ℂ := denseSeq ℂ with hd
  set du : ℕ → unitInterval := denseSeq unitInterval with hdu
  set P1 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.1 with hP1
  set P2 : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.1 with hP2
  set S : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → RawCurve := fun x => x.2.1.2.2 with hS
  set G : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.1 with hG
  set F : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K2, Sph) := fun x => x.2.2.1.2.1 with hF
  set E : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph) := fun x => x.2.2.1.2.2 with hE
  set η : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(ℝ, ℂ) := fun x => x.2.2.2 with hη
  have mP1 : Measurable P1 := measurable_fst.comp (measurable_fst.comp measurable_snd)
  have mP2 : Measurable P2 :=
    measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mS : Measurable S :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
  have mG : Measurable G :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have mF : Measurable F := measurable_fst.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mE : Measurable E := measurable_snd.comp
    (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have mη : Measurable η := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have mobs : Measurable fun I : AnnularCut =>
      (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have mI : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.1 :=
    measurable_fst.comp measurable_fst
  have mpaths : Measurable fun I : AnnularCut => I.outer.paths := by
    have h1 : Measurable fun M : OuterObservation =>
        (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots) := comap_measurable _
    exact (measurable_fst.comp h1).comp (measurable_fst.comp mobs)
  have mstub : Measurable fun I : AnnularCut => I.stub :=
    measurable_fst.comp (measurable_snd.comp mobs)
  have mtime : Measurable fun I : AnnularCut => I.time :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp mobs))
  have mmod : Measurable fun I : AnnularCut => I.modulus :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs)))
  have mdrv : Measurable fun I : AnnularCut => I.driver := measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp mobs))))
  have mU : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) => x.1.2 :=
    measurable_snd.comp measurable_fst
  set T : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.time with hT
  set M : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℝ := fun x => x.1.1.modulus with hMdef
  have mT : Measurable T := mtime.comp mI
  have mM : Measurable M := mmod.comp mI
  -- the open sets of the three codes
  set VG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVG
  set ClG : Set ((RawCurve × RawCurve) × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClG
  set OG : Set ((RawCurve × RawCurve) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1 ∪ range p.1.2)ᶜ (pt 0)} with hOG
  set VF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ AnnularCut.ring (Real.exp p.1.2)} with hVF
  set ClF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ) :=
    {p | p.2 ∈ closedRing (Real.exp p.1.2)} with hClF
  set OF : Set (((RawCurve × RawCurve × RawCurve) × ℝ) × Sph) :=
    {p | p.2 ∈ connectedComponentIn (range p.1.1.1 ∪ range p.1.1.2.1)ᶜ (pt 0) ∧
      p.2 ∈ connectedComponentIn (range p.1.1.2.2)ᶜ pole} with hOF
  set VE : Set (RawCurve × ℂ) := {p | p.2 ∈ ball (0 : ℂ) 1} with hVE
  set ClE : Set (RawCurve × ℂ) := {p | p.2 ∈ closedBall (0 : ℂ) 1} with hClE
  set OE : Set (RawCurve × Sph) := {p | p.2 ∈ connectedComponentIn (range p.1)ᶜ pole} with hOE
  have hOGo : IsOpen OG := by
    refine isOpen_comp_compl (fun p : RawCurve × RawCurve => range p.1 ∪ range p.2)
      (fun p => (isClosed_range_raw _).union (isClosed_range_raw _)) (fun K hK => ?_) (pt 0)
    have e : {p : RawCurve × RawCurve | Disjoint K (range p.1 ∪ range p.2)} =
        (Prod.fst ⁻¹' {p : RawCurve | Disjoint K (range p)}) ∩
          (Prod.snd ⁻¹' {p : RawCurve | Disjoint K (range p)}) := by
      ext p
      exact disjoint_union_right
    rw [e]
    exact ((isOpen_range_disjoint hK).preimage continuous_fst).inter
      ((isOpen_range_disjoint hK).preimage continuous_snd)
  have hOEo : IsOpen OE := isOpen_comp_compl (fun p : RawCurve => range p)
    (fun p => isClosed_range_raw _) (fun K hK => isOpen_range_disjoint hK) pole
  have hOFo : IsOpen OF := by
    have h1 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        (((p.1.1.1, p.1.1.2.1), p.2) : (RawCurve × RawCurve) × Sph) := by fun_prop
    have h2 : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × Sph =>
        ((p.1.1.2.2, p.2) : RawCurve × Sph) := by fun_prop
    exact (hOGo.preimage h1).inter (hOEo.preimage h2)
  have cG : MeasurableSet (Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOGo
  have cE : MeasurableSet (Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE) :=
    meas_code (W := univ) isOpen_univ (continuous_proj.comp continuous_snd).continuousOn
      (continuous_proj.measurable.comp measurable_snd)
      (isOpen_ball.preimage continuous_snd) (isClosed_closedBall.preimage continuous_snd)
      (subset_univ _) (subset_univ _) hOEo
  have cF : MeasurableSet
      (Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF) := by
    have hexp : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp p.1.2 := by fun_prop
    have hlo : Continuous fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
        Real.exp (-Real.exp p.1.2) := Real.continuous_exp.comp hexp.neg
    refine meas_code (W := {p | p.2 ≠ 0}) (isOpen_ne.preimage continuous_snd)
      (continuousOn_rc2 (P := (RawCurve × RawCurve × RawCurve) × ℝ) continuous_snd)
      (measurable_rc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      ?_ ?_ ?_ ?_ hOFo
    · exact (isOpen_lt hlo continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    · exact (isClosed_le hlo continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans hp.1)
    · exact fun p hp => norm_pos_iff.1 ((Real.exp_pos _).trans_le hp.1)
  -- the conditions
  set c1 := {x | Curve.ofRaw (P1 x) = x.1.1.outer.paths.1} with hc1
  set c2 := {x | Curve.ofRaw (P2 x) = x.1.1.outer.paths.2} with hc2
  set c3 := {x | Curve.ofRaw (S x) = x.1.1.stub} with hc3
  set c4 := {x | ((P1 x, P2 x), G x) ∈
    Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG} with hc4
  set c5 := {x | G x (proj 0) = pt 0} with hc5
  set c6 := {x | 0 < (circleD fun z => value (G x (proj z))).re ∧
    (circleD fun z => value (G x (proj z))).im = 0} with hc6
  set c7 := {x | (((P1 x, P2 x, S x), Real.log (M x)), F x) ∈
    Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF} with hc7
  set c8 := {x | (S x, E x) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE} with hc8
  set c9 := {x | E x (proj 0) = pole} with hc9
  set c10 := {x | circleD (fun z => (value (E x (proj z)))⁻¹) = (Real.exp (-T x) : ℂ)} with hc10
  set c11 := {x | ∀ q : ℚ, η x q = exteriorTipM x.1.2 q} with hc11
  set c12 := {x | S x 0 = pt 0 ∧ ∀ n, 0 < (du n : ℝ) →
    S x (du n) = pt (η x (T x + Real.log (du n)))} with hc12
  set c13 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring (M x) →
    dist (d n) 1 < 1 / (k + 1) → ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
      G x w = F x (rc (Real.log (M x)) (d n))} with hc13
  set c14 := {x | ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)} →
    dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
      dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
      E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))} with hc14
  have m1 : MeasurableSet c1 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP1)
      (measurable_fst.comp (mpaths.comp mI))
  have m2 : MeasurableSet c2 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mP2)
      (measurable_snd.comp (mpaths.comp mI))
  have m3 : MeasurableSet c3 :=
    measurableSet_eq_fun (CurveBorel.continuous_ofRaw.measurable.comp mS) (mstub.comp mI)
  have m4 : MeasurableSet c4 := ((mP1.prodMk mP2).prodMk mG) cG
  have eG : ∀ z : ℂ, Measurable fun x => G x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mG
  have eE : ∀ z : ℂ, Measurable fun x => E x (proj z) := fun z =>
    (continuous_eval_const (proj z)).measurable.comp mE
  have m5 : MeasurableSet c5 := measurableSet_eq_fun (eG 0) measurable_const
  have mD : ∀ {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {φ : Sph → ℂ}, Measurable φ → Measurable fun x => circleD (fun z => φ (H x (proj z))) := by
    intro H hH φ hφ
    unfold circleD
    refine (continuous_const_smul ((2 * π * Complex.I : ℂ)⁻¹)).measurable.comp
      (meas_circ _ _ (fun x z => ((z - 0) ^ 2)⁻¹ • φ (H x (proj z))) ?_)
    have hev : Measurable fun p : C(K1, Sph) × ℝ =>
        p.1 (proj (circleMap 0 (1 / 2) p.2)) :=
      (continuous_eval.comp (continuous_fst.prodMk
        ((continuous_proj.comp (continuous_circleMap _ _)).comp continuous_snd))).measurable
    have hg : Measurable fun p : _ × ℝ => φ ((H p.1) (proj (circleMap 0 (1 / 2) p.2))) := by
      exact hφ.comp (hev.comp ((hH.comp measurable_fst).prodMk measurable_snd))
    have hk : Measurable fun p : ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))) × ℝ =>
        ((circleMap 0 (1 / 2) p.2 - 0) ^ 2)⁻¹ :=
      ((((continuous_circleMap _ _).measurable.comp measurable_snd).sub_const _).pow_const _).inv
    exact hk.smul hg
  have m6 : MeasurableSet c6 := by
    have h := mD mG measurable_value
    exact (measurableSet_lt measurable_const (Complex.measurable_re.comp h)).inter
      (measurableSet_eq_fun (Complex.measurable_im.comp h) measurable_const)
  have m7 : MeasurableSet c7 :=
    (((mP1.prodMk (mP2.prodMk mS)).prodMk (Real.measurable_log.comp mM)).prodMk mF) cF
  have m8 : MeasurableSet c8 := (mS.prodMk mE) cE
  have m9 : MeasurableSet c9 := measurableSet_eq_fun (eE 0) measurable_const
  have m10 : MeasurableSet c10 := by
    have h := mD mE (φ := fun y => (value y)⁻¹) measurable_value.inv
    exact measurableSet_eq_fun h
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp mT.neg))
  have mcoe : Measurable fun U : C(ℝ, ℝ) => (U : ℝ → ℝ) :=
    Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have m11 : MeasurableSet c11 := by
    rw [hc11, setOf_forall]
    refine MeasurableSet.iInter fun q => measurableSet_eq_fun ?_ ?_
    · exact (continuous_eval_const (q : ℝ)).measurable.comp mη
    · exact (measurable_exteriorTipM _).comp (mcoe.comp mU)
  have m12 : MeasurableSet c12 := by
    have e : c12 = {x | S x 0 = pt 0} ∩ ⋂ n : ℕ, {x | 0 < (du n : ℝ) →
        S x (du n) = pt (η x (T x + Real.log (du n)))} := by
      ext x
      simp only [hc12, mem_setOf_eq, mem_inter_iff, mem_iInter]
    rw [e]
    refine MeasurableSet.inter (measurableSet_eq_fun
      ((continuous_eval_const 0).measurable.comp mS) measurable_const)
      (MeasurableSet.iInter fun n => ?_)
    by_cases hn : 0 < (du n : ℝ)
    · simp only [hn, true_implies]
      refine measurableSet_eq_fun ((continuous_eval_const (du n)).measurable.comp mS)
        (isOpenEmbedding_pt.continuous.measurable.comp ?_)
      have hev : Measurable fun p : C(ℝ, ℂ) × ℝ => p.1 p.2 :=
        (continuous_eval.measurable)
      exact hev.comp (mη.prodMk (mT.add_const _))
    · simp only [hn, false_implies, setOf_true, MeasurableSet.univ]
  have mring : ∀ n, MeasurableSet {x | d n ∈ AnnularCut.ring (M x)} := fun n =>
    (measurableSet_lt (Real.measurable_exp.comp mM.neg) measurable_const).inter
      (MeasurableSet.const _)
  have mstrip : ∀ n, MeasurableSet {x | d n ∈ {w : ℂ | w.re ∈ Ioo 0 (M x)}} := fun n =>
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_const).inter
      (measurableSet_lt measurable_const mM)
  have mFev : ∀ {z : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → ℂ}, Measurable z →
      Measurable fun x => F x (rc (Real.log (M x)) (z x)) := by
    intro z hz
    have hev : Measurable fun p : C(K2, Sph) × K2 => p.1 p.2 := continuous_eval.measurable
    exact hev.comp (mF.prodMk (measurable_rc.comp ((Real.measurable_log.comp mM).prodMk hz)))
  have mhit : ∀ (r : ℝ) {H : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) → C(K1, Sph)}, Measurable H →
      ∀ {c : _ → ℂ}, Measurable c → ∀ {y : _ → Sph}, Measurable y →
      MeasurableSet {x | ∃ w : K1, dist (w : ℂ) (c x) ≤ r ∧ H x w = y x} := by
    intro r H hH c hc y hy
    exact (hH.prodMk (hc.prodMk hy)) (isClosed_hit r).measurableSet
  have hlim : ∀ (A : ℕ → Set ((AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
      (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ))))
      (B : ℕ → ℕ → Set _) (C : ℕ → ℕ → Set _), (∀ n, MeasurableSet (A n)) →
      (∀ k n, MeasurableSet (B k n)) → (∀ m n, MeasurableSet (C m n)) →
      MeasurableSet {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} := by
    intro A B C hA hB hC
    have e : {x | ∀ m, ∃ k, ∀ n, x ∈ A n → x ∈ B k n → x ∈ C m n} =
        ⋂ m, ⋃ k, ⋂ n, (A n)ᶜ ∪ ((B k n)ᶜ ∪ C m n) := by
      ext x
      simp only [mem_setOf_eq, mem_iInter, mem_iUnion, mem_union, mem_compl_iff,
        ← imp_iff_not_or]
    rw [e]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
      (hA n).compl.union ((hB k n).compl.union (hC m n))
  have m13 : MeasurableSet c13 :=
    hlim _ (fun k n => {_x | dist (d n) 1 < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧
        G x w = F x (rc (Real.log (M x)) (d n))}) mring (fun k n => MeasurableSet.const _)
      (fun m n => mhit _ mG measurable_const (mFev measurable_const))
  have m14 : MeasurableSet c14 := by
    have mc : Measurable fun x : (AnnularCut × C(ℝ, ℝ)) × ((RawCurve × RawCurve × RawCurve) ×
        (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ)) =>
        cis (-fracTurn (x.1.2 (T x))) := by
      have hev : Measurable fun p : C(ℝ, ℝ) × ℝ => p.1 p.2 := continuous_eval.measurable
      have hcis : Measurable cis := by
        unfold cis
        fun_prop
      have hfr : Measurable fracTurn := by
        unfold fracTurn
        exact Complex.measurable_arg.comp hcis
      exact hcis.comp (hfr.comp (hev.comp (mU.prodMk mT))).neg
    refine hlim _ (fun k n => {x | dist (d n) (x.1.1.driver * Complex.I) < 1 / (k + 1)})
      (fun m n => {x | ∃ w : K1, dist (w : ℂ) (cis (-fracTurn (x.1.2 (T x)))) ≤ 1 / (m + 1) ∧
        E x w = F x (rc (Real.log (M x)) (Complex.exp (d n - M x)))}) mstrip (fun k n => ?_)
      (fun m n => mhit _ mE mc (mFev ?_))
    · refine measurableSet_lt (measurable_const.dist ?_) measurable_const
      exact (Complex.measurable_ofReal.comp (mdrv.comp mI)).mul_const _
    · exact Complex.measurable_exp.comp
        (measurable_const.sub (Complex.measurable_ofReal.comp mM))
  set R := c1 ∩ c2 ∩ c3 ∩ c4 ∩ c5 ∩ c6 ∩ c7 ∩ c8 ∩ c9 ∩ c10 ∩ c11 ∩ c12 ∩ c13 ∩ c14 with hRdef
  have mR : MeasurableSet R :=
    (((((((((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter m8).inter
      m9).inter m10).inter m11).inter m12).inter m13).inter m14)
  refine ⟨(RawCurve × RawCurve × RawCurve) × (C(K1, Sph) × C(K2, Sph) × C(K1, Sph)) × C(ℝ, ℂ),
    inferInstance, inferInstance, R, mR, ?_⟩
  intro I hgood hfsub hfc hM hext htip hforce hfits U hU
  set e := rayOf U with he
  have hgen : e.generated :=
    generated_of_exteriorGenerated U.continuous hU fun _ => ⟨le_rfl, Real.two_pi_pos.le⟩
  have hηc : Continuous e.η := continuous_iff_continuousAt.2 fun s =>
    ((hgen (s + 1)).2.2.1.continuousAt (Iic_mem_nhds (by linarith)))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
  have hwt : e.w I.time = -fracTurn (U I.time) := rfl
  -- facts on the cut
  have hdg := hgood.2.2.2.1
  have hreg : IsRegion I.outer.region := hdg.1.2.1
  have hpole : pole ∉ I.outer.region := fun h => by
    have h1 := connectedComponentIn_subset _ _ h
    exact h1 (Or.inl (hgood.1 ▸ finish_mem_trace _))
  have hIreg : IsRegion I.region := hext.1.2.1
  have hballcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hballb : closure (ball (0 : ℂ) 1) ⊆ closedBall 0 1 := closure_ball_subset_closedBall
  have hballc : IsConnected (ball (0 : ℂ) 1) :=
    ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩
  have hringcl := closure_ring hM
  have hringb : closure (AnnularCut.ring I.modulus) ⊆ closedBall 0 1 := by
    rw [hringcl]; exact fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hexpM : Real.exp (Real.log I.modulus) = I.modulus := Real.exp_log hM
  obtain ⟨gc, gbij, ghol, gbd⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hdg
  rw [hballcl] at gc gbd
  have iM := ringMap_of_extended hM hext
  have h1mem : (1 : ℂ) ∈ closedRing I.modulus := by
    refine ⟨?_, by simp⟩
    rw [norm_one]; exact Real.exp_le_one_iff.2 (by linarith)
  have hringNB : ∀ y ∈ closedRing I.modulus, NeBot (𝓝[AnnularCut.ring I.modulus] y) :=
    fun y hy => mem_closure_iff_nhdsWithin_neBot.1 (hringcl ▸ hy)
  have hFregion : ∀ y ∈ AnnularCut.ring I.modulus, I.map (pt y) ∈ I.outer.region := fun y hy =>
    (iM.bij.mapsTo hy).1
  have hdl : ∀ w0 : ℂ, I.diskLog =ᶠ[𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] w0] fun w =>
      value (InverseOn I.outer.diskChart disc (I.map (pt (Complex.exp (w - I.modulus))))) := by
    intro w0
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hp : I.map (pt (Complex.exp (w - I.modulus))) ≠ pole := fun h =>
      hpole (h ▸ hFregion _ (exp_strip_mem hw))
    change value (InverseOn I.outer.diskChart disc
      (pt (value (I.map (pt (Complex.exp (w - I.modulus))))))) = _
    rw [pt_value hp]
  -- the outer edge of the map of the ring
  have n2 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z))))
      (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
    have h := hfits.1.congr' (hdl _)
    have h2 := (tendsto_strip_iff I.modulus (I.modulus : ℂ)
      (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 1)).1 h
    rwa [sub_self, Complex.exp_zero] at h2
  -- a limit of the outer chart pins down the value at a point of the closed ring
  have hlimval : ∀ (g1 : ℂ → Sph), ContinuousOn g1 (closedRing I.modulus) →
      MapsTo g1 (AnnularCut.ring I.modulus) I.outer.region →
      ∀ y ∈ closedRing I.modulus, ∀ a ∈ closedBall (0 : ℂ) 1,
      Tendsto (fun z => value (InverseOn I.outer.diskChart disc (g1 z)))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 a) → g1 y = I.outer.diskChart (pt a) := by
    intro g1 hg1 hm y hy a ha h
    have := hringNB y hy
    have hx : ∀ᶠ z in 𝓝[AnnularCut.ring I.modulus] y,
        value (InverseOn I.outer.diskChart disc (g1 z)) ∈ closedBall (0 : ℂ) 1 ∧
        I.outer.diskChart (pt (value (InverseOn I.outer.diskChart disc (g1 z)))) = g1 z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      obtain ⟨w, hw, hfw⟩ := gbij.surjOn (hm hz)
      have hex : ∃ p, p ∈ disc ∧ I.outer.diskChart p = g1 z := ⟨pt w, mem_image_of_mem pt hw, hfw⟩
      obtain ⟨h1, h2⟩ := Classical.epsilon_spec hex
      obtain ⟨w', hw', he'⟩ := h1
      have hv : value (InverseOn I.outer.diskChart disc (g1 z)) = w' := by
        unfold InverseOn
        rw [← he']; rfl
      rw [hv, he']
      exact ⟨ball_subset_closedBall hw', h2⟩
    have t1 : Tendsto g1 (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (g1 y)) :=
      (hg1 y hy).mono_left (nhdsWithin_mono _ fun z hz => ⟨hz.1.le, hz.2.le⟩)
    have t2 : Tendsto (fun z => I.outer.diskChart
        (pt (value (InverseOn I.outer.diskChart disc (g1 z)))))
        (𝓝[AnnularCut.ring I.modulus] y) (𝓝 (I.outer.diskChart (pt a))) :=
      (gc a ha).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hx.mono fun z hz => hz.1⟩)
    exact tendsto_nhds_unique t1 (t2.congr' (hx.mono fun z hz => hz.2))
  have h1ball : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have e2 : I.map (pt 1) = I.outer.diskChart (pt 1) :=
    hlimval _ iM.cont hFregion 1 h1mem 1 h1ball n2
  have htimereg : ∀ w ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus}, I.logPoint w ∈ I.region := fun w hw =>
    iM.bij.mapsTo (exp_strip_mem hw)
  have hlogc : ContinuousOn I.logPoint {w : ℂ | w.re ∈ Ioo 0 I.modulus} := by
    refine iM.cont.comp (Complex.continuous_exp.comp
      (continuous_id.sub continuous_const)).continuousOn fun w hw => ?_
    have := exp_strip_mem hw
    exact ⟨this.1.le, this.2.le⟩
  -- the stub and the region seen from it
  set Sp := stubPath e.η hηc h0 I.time with hSp
  have hrange : range Sp = pt '' e.trace I.time := range_stubPath hηc h0 I.time
  have hstubmem : I.stub = e.prefixTo I.time → I.stub.trace = range Sp := fun h => by
    rw [h, prefixTo_eq_ofRaw hηc h0, trace_ofRaw]
  have hUreg : ∀ {Sc : RawCurve}, range Sc = pt '' e.trace I.time →
      connectedComponentIn (range Sc)ᶜ pole = unboundedComp (e.trace I.time) := fun h => by
    rw [h]; rfl
  have hsubU : I.stub = e.prefixTo I.time →
      I.region ⊆ unboundedComp (e.trace I.time) := by
    intro h y hy
    have h2 : y ∈ connectedComponentIn I.stub.traceᶜ pole := by
      by_contra hn
      exact hy.2 hn
    rwa [hstubmem h, hrange] at h2
  constructor
  · rintro ⟨hstub, hread⟩
    obtain ⟨p1, hp1⟩ := CurveBorel.ofRaw_surjective I.outer.paths.1
    obtain ⟨p2, hp2⟩ := CurveBorel.ofRaw_surjective I.outer.paths.2
    have hspec := IGBlueprint.Lib.N74_1Scale.inv_spec hgen I.time
    have hEext : Extended (e.inv I.time) disc (unboundedComp (e.trace I.time)) := hspec.1.1
    obtain ⟨ec, -, -, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hEext
    rw [hballcl] at ec
    let gG : C(K1, Sph) := ⟨fun w => I.outer.diskChart (pt w), gc.restrict⟩
    let gF : C(K2, Sph) := ⟨fun p => I.map (pt (ringPt I.modulus p)),
      iM.cont.comp_continuous (continuous_ringPt _) (ringPt_mem hM)⟩
    let gE : C(K1, Sph) := ⟨fun w => e.inv I.time (pt w), ec.restrict⟩
    let ηc : C(ℝ, ℂ) := ⟨e.η, hηc⟩
    have hGw : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := fun w hw => by
      change I.outer.diskChart (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hEw : ∀ w ∈ closedBall (0 : ℂ) 1, gE (proj w) = e.inv I.time (pt w) := fun w hw => by
      change e.inv I.time (pt (proj w : ℂ)) = _
      rw [proj_val hw]
    have hFz : ∀ z ∈ closedRing I.modulus,
        gF (rc (Real.log I.modulus) z) = I.map (pt z) := fun z hz => by
      change I.map (pt (ringPt I.modulus (rc (Real.log I.modulus) z))) = _
      rw [ringPt_rc hM hz]
    have hr1 : (Curve.ofRaw p1).trace = range p1 := trace_ofRaw p1
    have hr2 : (Curve.ofRaw p2).trace = range p2 := trace_ofRaw p2
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← hr1, ← hr2, hp1, hp2]; rfl
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    refine ⟨((p1, p2, Sp), (gG, gF, gE), ηc), ?_⟩
    have k1 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c1 := hp1
    have k2 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c2 := hp2
    have k3 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c3 := by
      change Curve.ofRaw Sp = I.stub
      rw [hstub, prefixTo_eq_ofRaw hηc h0]
    have k4 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c4 := by
      refine code_complete (Vq := ball 0 1) (U := I.outer.region) (f := I.outer.diskChart)
        (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl) (fun y => by rw [hOut]; rfl)
        isOpen_ball hballb hdg fun x hx => ?_
      rw [hballcl] at hx
      exact hGw x hx
    have k5 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c5 := by
      change gG (proj 0) = pt 0
      rw [hGw 0 h0b]; exact hgood.2.2.1
    have k6 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c6 := by
      have hD : (circleD fun z => value (gG (proj z))) =
          deriv (localCoord I.outer.diskChart) 0 := by
        rw [← circleD_value hdg hpole]
        exact circleD_congr fun z hz => by rw [hGw z hz]
      change 0 < (circleD fun z => value (gG (proj z))).re ∧
        (circleD fun z => value (gG (proj z))).im = 0
      rw [hD]
      exact ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
    have k7 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c7 := by
      refine code_complete (Vq := AnnularCut.ring I.modulus) (U := I.region) (f := I.map)
        (fun x => ?_) (fun x => ?_) (fun y => ?_) (isOpen_ring _) hringb hext fun x hx => ?_
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · change (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
          y ∈ connectedComponentIn (range Sp)ᶜ pole) ↔ _
        rw [← hOut, ← hstubmem hstub]
        change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
          y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
        rw [notMem_compl_iff]
      · rw [hringcl] at hx
        exact hFz x hx
    have k8 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c8 := by
      refine code_complete (Vq := ball 0 1) (U := unboundedComp (e.trace I.time))
        (f := e.inv I.time) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrange]; rfl) isOpen_ball hballb hEext fun x hx => ?_
      rw [hballcl] at hx
      exact hEw x hx
    have k9 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c9 := by
      change gE (proj 0) = pole
      rw [hEw 0 h0b]; exact hspec.1.2.1
    have k10 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c10 := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ)
      rw [← hspec.1.2.2, ← circleD_invValue hEext hspec.1.2.1 h0U]
      exact circleD_congr fun z hz => by rw [hEw z hz]
    have k11 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c11 := fun q => rfl
    have k12 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c12 := by
      refine ⟨?_, fun n hn => ?_⟩
      · change Sp 0 = pt 0
        rw [hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      · change Sp (du n) = pt (e.η (I.time + Real.log (du n)))
        rw [hSp, stubPath_apply, if_neg (not_le.2 hn)]
    have k13 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c13 := by
      intro m
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (iM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩) hFregion 1 1
        (denseRange_denseSeq ℂ)).1 n2 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change I.outer.diskChart (pt w) = gF (rc (Real.log I.modulus) (d n))
      rw [hfw, hFz _ ⟨hn.1.le, hn.2.le⟩]
    have k14 : ((I, U), ((p1, p2, Sp), (gG, gF, gE), ηc)) ∈ c14 := by
      intro m
      have hread' : Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
          (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
          (𝓝 (cis (-fracTurn (U I.time)))) := hread
      obtain ⟨k, hk⟩ := (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
        (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).1 hread' m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hw, hdw, hfw⟩ := hk n hn hdist
      refine ⟨⟨w, hw⟩, hdw, ?_⟩
      change e.inv I.time (pt w) =
        gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus)))
      have hex := exp_strip_mem hn
      rw [hfw, hFz _ ⟨hex.1.le, hex.2.le⟩]
      rfl
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩, k14⟩
  · rintro ⟨⟨⟨p1, p2, Sc⟩, ⟨gG, gF, gE⟩, ηc⟩, hz⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, k11⟩, k12⟩, k13⟩,
      k14⟩ := hz
    change Curve.ofRaw p1 = I.outer.paths.1 at k1
    change Curve.ofRaw p2 = I.outer.paths.2 at k2
    change Curve.ofRaw Sc = I.stub at k3
    change ((p1, p2), gG) ∈ Code (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) VG ClG OG at k4
    change gG (proj 0) = pt 0 at k5
    change 0 < (circleD fun z => value (gG (proj z))).re ∧
      (circleD fun z => value (gG (proj z))).im = 0 at k6
    change (((p1, p2, Sc), Real.log I.modulus), gF) ∈
      Code (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ => rc p.1.2 p.2) VF ClF OF at k7
    change (Sc, gE) ∈ Code (fun p : RawCurve × ℂ => proj p.2) VE ClE OE at k8
    change gE (proj 0) = pole at k9
    change circleD (fun z => (value (gE (proj z)))⁻¹) = (Real.exp (-I.time) : ℂ) at k10
    change ∀ q : ℚ, ηc q = exteriorTipM U q at k11
    have k12a : Sc 0 = pt 0 := k12.1
    have k12b : ∀ n, 0 < (du n : ℝ) → Sc (du n) = pt (ηc (I.time + Real.log (du n))) := k12.2
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ AnnularCut.ring I.modulus → dist (d n) 1 < 1 / (k + 1) →
      ∃ w : K1, dist (w : ℂ) 1 ≤ 1 / (m + 1) ∧ gG w = gF (rc (Real.log I.modulus) (d n)) at k13
    change ∀ m : ℕ, ∃ k : ℕ, ∀ n, d n ∈ {w : ℂ | w.re ∈ Ioo 0 I.modulus} →
      dist (d n) (I.driver * Complex.I) < 1 / (k + 1) → ∃ w : K1,
        dist (w : ℂ) (cis (-fracTurn (U I.time))) ≤ 1 / (m + 1) ∧
        gE w = gF (rc (Real.log I.modulus) (Complex.exp (d n - I.modulus))) at k14
    have hηeq : (ηc : ℝ → ℂ) = e.η := by
      refine Rat.denseRange_cast.equalizer ηc.continuous hηc (funext fun q => ?_)
      exact k11 q
    have hSc : Sc = Sp := by
      have : (Sc : unitInterval → Sph) = Sp := by
        refine (denseRange_denseSeq unitInterval).equalizer Sc.continuous Sp.continuous
          (funext fun n => ?_)
        change Sc (du n) = Sp (du n)
        rcases (du n).2.1.lt_or_eq with hn | hn
        · rw [k12b n hn, hSp, stubPath_apply, if_neg (not_le.2 hn), hηeq]
        · have h00 : du n = 0 := Subtype.ext hn.symm
          rw [h00, k12a, hSp, stubPath_apply, if_pos (le_of_eq (by rfl))]
      exact DFunLike.coe_injective this
    have hstub : I.stub = e.prefixTo I.time := by
      rw [← k3, hSc, prefixTo_eq_ofRaw hηc h0]
    have hOut : I.outer.region = connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) := by
      rw [← trace_ofRaw p1, ← trace_ofRaw p2, k1, k2]; rfl
    have hrS : range Sc = pt '' e.trace I.time := by rw [hSc, hrange]
    have htr : I.stub.trace = range Sc := by rw [← k3, trace_ofRaw]
    have hOm : ∀ y, (y ∈ connectedComponentIn (range p1 ∪ range p2)ᶜ (pt 0) ∧
        y ∈ connectedComponentIn (range Sc)ᶜ pole) ↔ y ∈ I.region := fun y => by
      rw [← hOut, ← htr]
      change (y ∈ I.outer.region ∧ y ∈ connectedComponentIn I.stub.traceᶜ pole) ↔
        y ∈ I.outer.region ∧ y ∉ (connectedComponentIn I.stub.traceᶜ pole)ᶜ
      rw [notMem_compl_iff]
    have h0b : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    -- the outer chart
    have hGext : Extended (extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
        (closure (ball (0 : ℂ) 1))) disc I.outer.region :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [hOut]; rfl) isOpen_ball hballc hballb hreg
        continuous_proj.continuousOn k4
    set fG := extS (gq (fun p : (RawCurve × RawCurve) × ℂ => proj p.2) (p1, p2) gG)
      (closure (ball (0 : ℂ) 1)) with hfG
    have hfGw : ∀ w ∈ closedBall (0 : ℂ) 1, fG (pt w) = gG (proj w) := fun w hw => by
      rw [hfG, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hGg : ∀ w ∈ closedBall (0 : ℂ) 1, gG (proj w) = I.outer.diskChart (pt w) := by
      obtain ⟨fc, fbij, fhol, -⟩ := ext_facts (V := ball (0 : ℂ) 1) isOpen_ball hballb hGext
      rw [hballcl] at fc
      have hE : EqOn (fun z => fG (pt z)) (fun z => I.outer.diskChart (pt z)) (ball 0 1) := by
        refine disk_unique hpole fbij gbij fhol ghol ?_ hgood.2.2.1 ?_
          ⟨hgood.2.2.2.2.1, hgood.2.2.2.2.2.1⟩
        · rw [hfGw 0 h0b]; exact k5
        · have hD : (circleD fun z => value (gG (proj z))) = deriv (localCoord fG) 0 := by
            rw [← circleD_value hGext hpole]
            exact circleD_congr fun z hz => by rw [hfGw z hz]
          change 0 < (deriv (localCoord fG) 0).re ∧ (deriv (localCoord fG) 0).im = 0
          rw [← hD]
          exact k6
      have hE' := hE.of_subset_closure fc gc ball_subset_closedBall (by rw [hballcl])
      intro w hw
      rw [← hfGw w hw]
      exact hE' hw
    -- the map of the ring
    have hFext : Extended (extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus))) (pt '' AnnularCut.ring I.modulus) I.region := by
      refine code_sound (Vq := AnnularCut.ring I.modulus) (fun x => ?_) (fun x => ?_)
        (fun y => hOm y) (isOpen_ring _) (isConnected_ring hM) hringb hIreg ?_ k7
      · change x ∈ AnnularCut.ring (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM]
      · change x ∈ closedRing (Real.exp (Real.log I.modulus)) ↔ _
        rw [hexpM, hringcl]
      · refine (continuousOn_rc _).mono fun x hx => ?_
        rw [hringcl] at hx
        exact norm_pos_iff.1 ((Real.exp_pos _).trans_le hx.1)
    set fF := extS (gq (fun p : ((RawCurve × RawCurve × RawCurve) × ℝ) × ℂ =>
          rc p.1.2 p.2) ((p1, p2, Sc), Real.log I.modulus) gF)
        (closure (AnnularCut.ring I.modulus)) with hfF
    have hfFz : ∀ z ∈ closedRing I.modulus,
        fF (pt z) = gF (rc (Real.log I.modulus) z) := fun z hz => by
      rw [hfF, extS_pt (by rw [hringcl]; exact hz)]; rfl
    have fM := ringMap_of_extended hM hFext
    have hregion : I.region = I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole := by
      change I.outer.region \ (connectedComponentIn I.stub.traceᶜ pole)ᶜ = _
      rw [diff_compl]
    have n1 : Tendsto (fun z => value (InverseOn I.outer.diskChart disc (fF (pt z))))
        (𝓝[AnnularCut.ring I.modulus] 1) (𝓝 1) := by
      refine (tendsto_inverse_iff hdg (isOpen_ring I.modulus)
        (fM.cont.mono fun z hz => ⟨hz.1.le, hz.2.le⟩)
        (fun z hz => (fM.bij.mapsTo hz).1) 1 1 (denseRange_denseSeq ℂ)).2 fun m => ?_
      obtain ⟨k, hk⟩ := k13 m
      refine ⟨k, fun n hn hdist => ?_⟩
      obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
      refine ⟨w, w.2, hdw, ?_⟩
      change I.outer.diskChart (pt (w : ℂ)) = fF (pt (d n))
      rw [hfFz _ ⟨hn.1.le, hn.2.le⟩, ← hGg w w.2, proj_coe]
      exact hfw
    have e1 : fF (pt 1) = I.outer.diskChart (pt 1) :=
      hlimval _ fM.cont (fun z hz => (fM.bij.mapsTo hz).1) 1 h1mem 1 h1ball n1
    have hEq : EqOn (fun z => fF (pt z)) (fun z => I.map (pt z)) (closedRing I.modulus) := by
      have hΩ2 : IsOpen (connectedComponentIn I.stub.traceᶜ pole) := by
        rw [htr]
        exact (isClosed_range_raw Sc).isOpen_compl.connectedComponentIn
      have h0tr : pt 0 ∈ I.stub.trace := htr ▸ ⟨0, k12a⟩
      have h0fill : pt 0 ∈ (connectedComponentIn I.stub.traceᶜ pole)ᶜ := fun h =>
        connectedComponentIn_subset _ _ h h0tr
      have hpolec : pole ∈ connectedComponentIn I.stub.traceᶜ pole := by
        refine mem_connectedComponentIn fun h => ?_
        rw [htr, hrS] at h
        obtain ⟨z, -, hz⟩ := h
        exact pt_ne_pole z hz
      have hne : (closure (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole) ∩
          (connectedComponentIn I.stub.traceᶜ pole)ᶜ).Nonempty := by
        by_contra hn
        set W := connectedComponentIn I.stub.traceᶜ pole with hW
        have hfill : Wᶜ = I.outer.region \ closure (I.outer.region ∩ W) := by
          apply Subset.antisymm
          · exact fun y hy => ⟨hfsub hy, fun h => hn ⟨y, h, hy⟩⟩
          · exact fun y hy h => hy.2 (subset_closure ⟨hy.1, h⟩)
        have hclopen : IsClopen Wᶜ := ⟨hΩ2.isClosed_compl, by
          rw [hfill]; exact hreg.1.sdiff isClosed_closure⟩
        rcases isClopen_iff.1 hclopen with h | h
        · rw [h] at h0fill; exact h0fill
        · have : pole ∈ Wᶜ := h ▸ mem_univ _
          exact this hpolec
      have hr1' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => fF (pt z)) := hregion ▸ fM
      have hr2' : RingMap I.modulus (I.outer.region ∩ connectedComponentIn I.stub.traceᶜ pole)
          (fun z => I.map (pt z)) := hregion ▸ iM
      refine ring_unique hM (y1 := I.outer.diskChart (pt 1))
        (κ := fun p => value (InverseOn I.outer.diskChart disc p)) hreg.1 hΩ2 ?_
        (fun h => hpole h.1) hne hr1' hr2' ?_ e1 e2 n1 n2 ?_
      · exact fun y hy => hfsub hy
      · exact gbd 1 h1ball (by simp)
      · intro y hy
        obtain ⟨a, ha, h0⟩ := hfits.2.2 y hy
        have h := h0.congr' (hdl _)
        refine ⟨a, ha, ?_⟩
        have h2 := (tendsto_strip_iff I.modulus ((I.modulus : ℂ) + y * Complex.I)
          (fun z => value (InverseOn I.outer.diskChart disc (I.map (pt z)))) (𝓝 (cis a))).1 h
        rwa [add_sub_cancel_left] at h2
    -- the exterior chart
    have hUr : IsRegion (unboundedComp (e.trace I.time)) := by
      have hpm : pole ∈ (range Sc)ᶜ := by
        rw [hrS]
        rintro ⟨z, -, hz⟩
        exact pt_ne_pole z hz
      rw [← hUreg hrS]
      exact ⟨(isClosed_range_raw Sc).isOpen_compl.connectedComponentIn,
        isConnected_connectedComponentIn_iff.2 hpm⟩
    have hEext : Extended (extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE)
        (closure (ball (0 : ℂ) 1))) disc (unboundedComp (e.trace I.time)) :=
      code_sound (Vq := ball 0 1) (fun x => Iff.rfl) (fun x => by rw [hballcl]; rfl)
        (fun y => by rw [← hUreg hrS]; rfl) isOpen_ball hballc hballb hUr
        continuous_proj.continuousOn k8
    set fE := extS (gq (fun p : RawCurve × ℂ => proj p.2) Sc gE) (closure (ball (0 : ℂ) 1)) with hfE
    have hfEw : ∀ w ∈ closedBall (0 : ℂ) 1, fE (pt w) = gE (proj w) := fun w hw => by
      rw [hfE, extS_pt (by rw [hballcl]; exact hw)]; rfl
    have hinv : e.inv I.time = fE := by
      have h0U : pt 0 ∉ unboundedComp (e.trace I.time) := fun h =>
        connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert _ _))
      have h0E : fE (pt 0) = pole := by rw [hfEw 0 h0b]; exact k9
      refine IGBlueprint.Lib.N74_1Scale.inv_eq hgen I.time ⟨hEext, h0E, ?_⟩ fun x hx => ?_
      · rw [← circleD_invValue hEext h0E h0U, ← k10]
        exact circleD_congr fun z hz => by rw [hfEw z hz]
      · rw [hfE]
        refine extS_off fun h => hx ?_
        change x ∈ closure (pt '' ball (0 : ℂ) 1)
        rw [closure_image_pt hballb]
        exact h
    refine ⟨hstub, ?_⟩
    change Tendsto (fun w => value (InverseOn (e.inv I.time) disc (I.logPoint w)))
      (𝓝[{w : ℂ | w.re ∈ Ioo 0 I.modulus}] (I.driver * Complex.I))
      (𝓝 (cis (-fracTurn (U I.time))))
    rw [hinv]
    refine (tendsto_inverse_iff hEext (isOpen_strip I.modulus) hlogc
      (fun w hw => hsubU hstub (htimereg w hw)) _ _ (denseRange_denseSeq ℂ)).2 fun m => ?_
    obtain ⟨k, hk⟩ := k14 m
    refine ⟨k, fun n hn hdist => ?_⟩
    obtain ⟨w, hdw, hfw⟩ := hk n hn hdist
    refine ⟨w, w.2, hdw, ?_⟩
    have hex := exp_strip_mem hn
    have hex' : Complex.exp (d n - I.modulus) ∈ closedRing I.modulus := ⟨hex.1.le, hex.2.le⟩
    change fE (pt (w : ℂ)) = I.map (pt (Complex.exp (d n - I.modulus)))
    rw [hfEw w w.2, proj_coe, hfw, ← hfFz _ hex']
    exact hEq hex'

end IGBlueprint.PieceRay

end Piece

section Piece
namespace IGBlueprint.PieceRay

theorem rayAnalytic : RayAnalytic := rayAnalytic_of_parts driverBorel tracedFromGen cutBorel

end IGBlueprint.PieceRay
end Piece

end Part_P31_rayAnalytic

section Part_GrowthAnalytic
section GA_Cross
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GACross

open MeasureTheory Set Filter IGBlueprint
open scoped Topology Pointwise

theorem sph_borel : BorelSpace Sph := ⟨rfl⟩

attribute [local instance] sph_borel

theorem run_projIcc (c : Curve) (t : ℝ) (ht : t ∈ unitInterval) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  rw [dif_pos ht, projIcc_of_mem zero_le_one ht]

theorem measurable_rep_eval : Measurable fun p : Curve × ℝ => p.1.rep (projIcc 0 1 zero_le_one p.2) := by
  have hp : Continuous fun p : RawCurve × ℝ => projIcc (0:ℝ) 1 zero_le_one p.2 :=
    (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp continuous_snd
  have h : Continuous fun p : RawCurve × ℝ => p.1 (projIcc 0 1 zero_le_one p.2) :=
    continuous_eval.comp (continuous_fst.prodMk hp)
  exact h.measurable.comp ((CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk measurable_snd)

theorem measurable_run : Measurable fun p : Curve × ℝ => p.1.run p.2 := by
  have h0 : Measurable fun p : Curve × ℝ => p.1.rep 0 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (0:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (0:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 0 = (0 : unitInterval) := projIcc_left _
    simpa only [Function.comp_def, e] using this
  have h1 : Measurable fun p : Curve × ℝ => p.1.rep 1 := by
    have := measurable_rep_eval.comp (measurable_fst.prodMk (measurable_const (a := (1:ℝ)))
      : Measurable fun p : Curve × ℝ => (p.1, (1:ℝ)))
    have e : projIcc (0:ℝ) 1 zero_le_one 1 = (1 : unitInterval) := projIcc_right _
    simpa only [Function.comp_def, e] using this
  have e : (fun p : Curve × ℝ => p.1.run p.2) = fun p => if p.2 ∈ unitInterval then
      p.1.rep (projIcc 0 1 zero_le_one p.2) else if p.2 < 0 then p.1.rep 0 else p.1.rep 1 := by
    funext p
    by_cases h : p.2 ∈ unitInterval
    · rw [if_pos h, run_projIcc _ _ h]
    · rw [if_neg h]
      unfold Curve.run
      rw [dif_neg h]
  rw [e]
  refine Measurable.ite (measurable_snd measurableSet_Icc) measurable_rep_eval ?_
  exact Measurable.ite (measurable_snd measurableSet_Iio) h0 h1

theorem measurable_value : Measurable value := by
  classical
  refine measurable_of_isOpen fun U hU => ?_
  have e : value ⁻¹' U = OnePoint.some '' U ∪ ({OnePoint.infty} ∩ {_p | (0:ℂ) ∈ U}) := by
    ext p
    induction p using OnePoint.rec with
    | infty => simp [value]
    | coe z => simp [value]
  rw [e]
  refine ((OnePoint.isOpen_image_coe.2 hU).measurableSet).union (MeasurableSet.inter ?_ (MeasurableSet.const _))
  exact isClosed_singleton.measurableSet

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem value_pt (z : ℂ) : value (pt z) = z := rfl

theorem pt_value {w : Sph} (h : w ≠ OnePoint.infty) : pt (value w) = w := by
  induction w using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

theorem pt_ne (z : ℂ) : pt z ≠ OnePoint.infty := OnePoint.coe_ne_infty z

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

/-! ### Sides of a closed set coded by a parameter -/

/-- The sets `G y` are closed, membership is Borel and so is missing a fixed compact set. -/
structure Code {Y : Type*} [MeasurableSpace Y] (G : Y → Set ℂ) : Prop where
  closed : ∀ y, IsClosed (G y)
  mem : MeasurableSet {p : Y × ℂ | p.2 ∈ G p.1}
  miss : ∀ K : Set ℂ, IsCompact K → MeasurableSet {y | Disjoint K (G y)}

/-- The countably many closed discs. -/
abbrev Disc := (ℚ × ℚ) × ℚ

def centre (i : Disc) : ℂ := (i.1.1 : ℝ) + (i.1.2 : ℝ) * Complex.I

def disc (i : Disc) : Set ℂ := Metric.closedBall (centre i) (i.2 : ℝ)

def inner (i : Disc) : Set ℂ := Metric.ball (centre i) (i.2 : ℝ)

/-- A chain of discs from `z` to `w`. -/
def Chain (l : List Disc) (z w : ℂ) : Prop :=
  ∃ h : l ≠ [], l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧ z ∈ inner (l.head h) ∧ w ∈ inner (l.getLast h)

theorem exists_disc {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ i : Disc, z ∈ inner i ∧ disc i ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  obtain ⟨a, ha0, ha1⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
  have hd : dist z (centre ((a, b), r)) < ε/4 := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    have h1 : |(z - centre ((a, b), r)).re| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    have h2 : |(z - centre ((a, b), r)).im| < ε/8 := by
      simp [centre, abs_lt]; constructor <;> linarith
    linarith
  refine ⟨((a, b), r), ?_, fun w hw => hsub ?_⟩
  · exact Metric.mem_ball.2 (lt_trans hd hr0)
  · have hw' : dist w (centre ((a, b), r)) ≤ r := Metric.mem_closedBall.1 hw
    rw [Metric.mem_ball]
    have := dist_triangle_right w z (centre ((a, b), r))
    linarith

/-- In the complement of a closed set, one component is reached by chains of discs that miss the set. -/
theorem mem_component_iff {F : Set ℂ} (hF : IsClosed F) (z w : ℂ) :
    w ∈ connectedComponentIn Fᶜ z ↔ ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w := by
  constructor
  · intro hw
    have hz : z ∈ Fᶜ := connectedComponentIn_nonempty_iff.1 ⟨w, hw⟩
    set R : Set ℂ := {w | ∃ l : List Disc, (∀ i ∈ l, Disjoint (disc i) F) ∧ Chain l z w} with hR
    have hRopen : IsOpen R := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨l, hl, h, hc, hzl, hxl⟩
      exact ⟨inner (l.getLast h), fun v hv => ⟨l, hl, h, hc, hzl, hv⟩, Metric.isOpen_ball, hxl⟩
    have hsub : ∀ i : Disc, disc i ⊆ Fᶜ → Disjoint (disc i) F := fun i hi =>
      disjoint_left.2 fun x hx => hi hx
    have hzR : z ∈ R := by
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hz
      refine ⟨[i], by simpa using hsub i hiU, by simp, List.isChain_singleton _, hi, hi⟩
    have hcl : ∀ x ∈ Fᶜ, x ∈ closure R → x ∈ R := by
      intro x hx hxc
      obtain ⟨i, hi, hiU⟩ := exists_disc hF.isOpen_compl hx
      obtain ⟨v, hvi, l, hl, h, hc, hzl, hvl⟩ := mem_closure_iff.1 hxc (inner i) Metric.isOpen_ball hi
      refine ⟨l ++ [i], ?_, by simp, ?_, ?_, by simpa using hi⟩
      · intro j hj
        rcases List.mem_append.1 hj with h' | h'
        · exact hl j h'
        · rw [List.mem_singleton.1 h']; exact hsub i hiU
      · refine List.isChain_append.2 ⟨hc, List.isChain_singleton _, fun a ha b hb => ?_⟩
        rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact ⟨v, hvl, hvi⟩
      · rw [List.head_append_of_ne_nil h]; exact hzl
    have hpre : IsPreconnected (connectedComponentIn Fᶜ z) := isPreconnected_connectedComponentIn
    have : connectedComponentIn Fᶜ z ⊆ R := by
      refine hpre.subset_of_closure_inter_subset hRopen ⟨z, mem_connectedComponentIn hz, hzR⟩ ?_
      rintro x ⟨hxc, hx⟩
      exact hcl x (connectedComponentIn_subset _ _ hx) hxc
    exact this hw
  · rintro ⟨l, hl, h, hc, hz, hw⟩
    have hin : ∀ i : Disc, inner i ⊆ disc i := fun i => Metric.ball_subset_closedBall
    have key : ∀ (l : List Disc) (h : l ≠ []), (∀ i ∈ l, Disjoint (disc i) F) →
        l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) →
        IsPreconnected (⋃ i ∈ l, inner i) := by
      intro l
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons a t ih =>
        intro _ hl hc
        by_cases ht : t = []
        · subst ht
          simpa [inner] using (convex_ball (centre a) (a.2 : ℝ)).isPreconnected
        have hu : (⋃ i ∈ a :: t, inner i) = inner a ∪ ⋃ i ∈ t, inner i := by simp
        rw [hu]
        obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil ht
        rw [List.isChain_cons_cons] at hc
        obtain ⟨v, hva, hvb⟩ := hc.1
        refine IsPreconnected.union v hva ?_ (convex_ball _ _).isPreconnected
          (ih ht (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hc.2)
        exact mem_biUnion (List.mem_cons_self) hvb
    have hsub : (⋃ i ∈ l, inner i) ⊆ Fᶜ := by
      refine iUnion₂_subset fun i hi x hx => ?_
      exact disjoint_left.1 (hl i hi) (hin i hx)
    exact (key l h hl hc).subset_connectedComponentIn (mem_biUnion (List.head_mem h) hz) hsub
      (mem_biUnion (List.getLast_mem h) hw)

section Sides

variable {Y : Type*} [MeasurableSpace Y] {G : Y → Set ℂ}

theorem measurableSet_component (hG : Code G) (w : ℂ) :
    MeasurableSet {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} := by
  have e : {p : Y × ℂ | p.2 ∈ connectedComponentIn (G p.1)ᶜ w} =
      ⋃ l : List Disc, (⋂ i ∈ {i | i ∈ l}, Prod.fst ⁻¹' {y | Disjoint (disc i) (G y)}) ∩
        Prod.snd ⁻¹' {z | Chain l w z} := by
    ext p
    simp only [mem_setOf_eq, mem_component_iff (hG.closed p.1), mem_iUnion, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ (measurable_snd ?_)
  · exact MeasurableSet.biInter (List.finite_toSet l).countable fun i _ =>
      measurable_fst (hG.miss _ (isCompact_closedBall _ _))
  · by_cases h : l ≠ [] ∧ l.IsChain (fun i j => (inner i ∩ inner j).Nonempty) ∧
        ∃ h : l ≠ [], w ∈ inner (l.head h)
    · have e : {z | Chain l w z} = inner (l.getLast h.1) := by
        ext z
        exact ⟨fun ⟨_, _, _, hz⟩ => hz, fun hz => ⟨h.1, h.2.1, h.2.2.2, hz⟩⟩
      rw [e]
      exact Metric.isOpen_ball.measurableSet
    · have e : {z | Chain l w z} = ∅ := by
        ext z
        exact ⟨fun ⟨h0, h1, h2, _⟩ => (h ⟨h0, h1, h0, h2⟩).elim, fun hz => hz.elim⟩
      rw [e]
      exact MeasurableSet.empty

end Sides

theorem run_eq (B : Curve) : B.run = fun t => B.rep (projIcc 0 1 zero_le_one t) := by
  funext t
  by_cases h : t ∈ unitInterval
  · exact run_projIcc B t h
  · unfold Curve.run
    rw [dif_neg h]
    by_cases h0 : t < 0
    · rw [if_pos h0, projIcc_of_le_left _ h0.le]; rfl
    · have h1 : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [if_neg h0, projIcc_of_right_le _ h1]; rfl

theorem continuous_run (B : Curve) : Continuous B.run := by
  rw [run_eq]
  exact B.rep.continuous.comp continuous_projIcc

theorem trace_eq (B : Curve) : B.trace = B.run '' Icc 0 1 := rfl

theorem isCompact_trace (B : Curve) : IsCompact B.trace := by
  rw [trace_eq]
  exact isCompact_Icc.image (continuous_run B)


end IGBlueprint.Piece.GACross

end GA_Cross

section GA_Disk
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GADisk

open MeasureTheory Set Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
open scoped Topology

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- A nonnegative function, continuous on a compact space and measurable in the parameter, vanishes
somewhere for a measurable set of parameters. -/
theorem measurableSet_exists_zero {X K : Type*} [MeasurableSpace X] [PseudoMetricSpace K]
    [CompactSpace K] {g : X → K → ℝ} (hc : ∀ x, Continuous (g x)) (hm : ∀ k, Measurable fun x => g x k)
    (h0 : ∀ x k, 0 ≤ g x k) : MeasurableSet {x | ∃ k, g x k = 0} := by
  cases isEmpty_or_nonempty K
  · have : {x : X | ∃ k : K, g x k = 0} = ∅ := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.empty
  have e : {x | ∃ k, g x k = 0} = ⋂ n : ℕ, ⋃ i : ℕ, {x | g x (denseSeq K i) < 1 / (n + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ n
      have ho : IsOpen {k | g x k < 1 / (n + 1)} := isOpen_lt (hc x) continuous_const
      obtain ⟨i, hi⟩ := (denseRange_denseSeq K).exists_mem_open ho
        ⟨k, by show g x k < 1 / (n + 1); rw [hk]; positivity⟩
      exact ⟨i, hi⟩
    · intro h
      choose i hi using h
      obtain ⟨k, -, φ, hφ, ht⟩ := isCompact_univ.tendsto_subseq (x := fun n => denseSeq K (i n))
        fun _ => mem_univ _
      refine ⟨k, ?_⟩
      have h1 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 (g x k)) :=
        ((hc x).tendsto k).comp ht
      have h2 : Tendsto (fun n => g x (denseSeq K (i (φ n)))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => h0 _ _) (fun n => (hi (φ n)).le) ?_
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hm _) measurable_const

/-! ### The maps -/

abbrev Ball := Metric.closedBall (0 : ℂ) 1
abbrev Maps := C(Ball, Sph)

instance : MeasurableSpace Maps := borel Maps
instance : BorelSpace Maps := ⟨rfl⟩

theorem maps_standard : StandardBorelSpace Maps := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem measurable_eval (z : Ball) : Measurable fun f : Maps => f z :=
  (ContinuousEvalConst.continuous_eval_const z).measurable

/-- The point of the closed disc nearest in the radial direction. -/
def clamp (z : ℂ) : Ball :=
  open Classical in
  if h : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨z, h⟩ else ⟨0, Metric.mem_closedBall_self zero_le_one⟩

theorem clamp_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : (clamp z : ℂ) = z := by
  unfold clamp
  rw [dif_pos h]

/-- The finite value of `f` at `z`. -/
def fval (f : Maps) (z : ℂ) : ℂ := value (f (clamp z))

theorem measurable_fval (z : ℂ) : Measurable fun f : Maps => fval f z :=
  measurable_value.comp (measurable_eval _)

/-- The polynomial with the listed rational coefficients. -/
def poly : List (ℚ × ℚ) → ℂ → ℂ
  | [], _ => 0
  | q :: l, z => ((q.1 : ℝ) + (q.2 : ℝ) * Complex.I) + z * poly l z

theorem continuous_poly : ∀ l, Continuous (poly l)
  | [] => continuous_const
  | q :: l => continuous_const.add (continuous_id.mul (continuous_poly l))

/-! ### The conditions -/

variable {X : Type*} [MeasurableSpace X] (a b : X → Curve)

/-- The traces of the two curves. -/
def cut (x : X) : Set Sph := (a x).trace ∪ (b x).trace

/-- The component of `0` in the complement. -/
def region (x : X) : Set Sph := connectedComponentIn (cut a b x)ᶜ (pt 0)

/-- The finite part of the cut. -/
def flat (x : X) : Set ℂ := pt ⁻¹' cut a b x

/-- A countable dense set of points of a closed disc. -/
def pts (i : Disc) : Set (GACross.disc i) := Classical.choose (exists_countable_dense (GACross.disc i))

theorem pts_countable (i : Disc) : (pts i).Countable :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).1

theorem pts_dense (i : Disc) : Dense (pts i) :=
  (Classical.choose_spec (exists_countable_dense (GACross.disc i))).2

structure DiskGood (x : X) (f : Maps) : Prop where
  zero : f (clamp 0) = pt 0
  miss : ∀ z : Ball, ‖(z : ℂ)‖ < 1 → f z ∉ cut a b x
  edge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x
  inj : ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → f z = f w → z = w
  holo : ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ, ∃ l : List (ℚ × ℚ),
    ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)
  deriv : ∃ d : ℂ, Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
    0 < d.re ∧ d.im = 0

/-! ### Measurability -/

variable {a b}

theorem isClosed_cut (x : X) : IsClosed (cut a b x) :=
  (isCompact_trace _).isClosed.union (isCompact_trace _).isClosed

theorem code_flat (ha : Measurable a) (hb : Measurable b) : Code (flat a b) where
  closed x := (isClosed_cut x).preimage continuous_pt
  mem := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {p : X × ℂ | pt p.2 ∈ (c p.1).trace} :=
      fun c hc => ((hc.comp measurable_fst).prodMk (continuous_pt.measurable.comp measurable_snd))
        IGBlueprint.Lib.N5_3.measurable_tracePoint
    exact (h a ha).union (h b hb)
  miss K hK := by
    have h : ∀ c : X → Curve, Measurable c → MeasurableSet {x | ∃ z ∈ K, pt z ∈ (c x).trace} := by
      intro c hc
      have : CompactSpace K := isCompact_iff_compactSpace.1 hK
      have key := measurableSet_exists_zero (X := X) (K := K × Icc (0:ℝ) 1)
        (g := fun x k => dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)))
        (fun x => (continuous_pt.comp (continuous_subtype_val.comp continuous_fst)).dist
          ((continuous_run (c x)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (measurable_const.dist (measurable_run.comp (hc.prodMk (measurable_const
          (a := (k.2 : ℝ))))))) (fun _ _ => dist_nonneg)
      have e : {x | ∃ z ∈ K, pt z ∈ (c x).trace} =
          {x | ∃ k : K × Icc (0:ℝ) 1, dist (pt (k.1 : ℂ)) ((c x).run (k.2 : ℝ)) = 0} := by
        ext x
        constructor
        · rintro ⟨z, hz, t, ht, e⟩
          exact ⟨(⟨z, hz⟩, ⟨t, ht⟩), dist_eq_zero.2 e.symm⟩
        · rintro ⟨⟨z, t⟩, h⟩
          exact ⟨z, z.2, t, t.2, (dist_eq_zero.1 h).symm⟩
      rw [e]
      exact key
    have e : {x | Disjoint K (flat a b x)} =
        ({x | ∃ z ∈ K, pt z ∈ (a x).trace} ∪ {x | ∃ z ∈ K, pt z ∈ (b x).trace})ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_union, not_or]
      constructor
      · intro hd
        exact ⟨fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inl h),
          fun ⟨z, hz, h⟩ => disjoint_left.1 hd hz (Or.inr h)⟩
      · rintro ⟨h1, h2⟩
        refine disjoint_left.2 fun z hz h => ?_
        rcases h with h | h
        exacts [h1 ⟨z, hz, h⟩, h2 ⟨z, hz, h⟩]
    rw [e]
    exact ((h a ha).union (h b hb)).compl

/-- When the cut reaches infinity, the region lies in the plane. -/
theorem region_eq {x : X} (hp : pole ∈ cut a b x) :
    region a b x = pt '' connectedComponentIn (flat a b x)ᶜ 0 := by
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hsub : (cut a b x)ᶜ ⊆ range pt := by
    intro w hw
    rcases eq_or_ne w OnePoint.infty with h | h
    · exact absurd (h ▸ hp) hw
    · exact ⟨value w, pt_value h⟩
  by_cases h0 : pt 0 ∈ cut a b x
  · rw [region, connectedComponentIn_eq_empty (not_not_intro h0),
      connectedComponentIn_eq_empty (F := (flat a b x)ᶜ) (not_not_intro h0), image_empty]
  apply Subset.antisymm
  · have hC : region a b x ⊆ (cut a b x)ᶜ := connectedComponentIn_subset _ _
    have himg : pt '' (pt ⁻¹' region a b x) = region a b x :=
      image_preimage_eq_of_subset (hC.trans hsub)
    have hpre : IsPreconnected (pt ⁻¹' region a b x) := by
      rw [← hind.isPreconnected_image, himg]
      exact isPreconnected_connectedComponentIn
    rw [← himg]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
      fun z hz => hC hz)
  · refine (isPreconnected_connectedComponentIn.image pt continuous_pt.continuousOn
      ).subset_connectedComponentIn ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact connectedComponentIn_subset (flat a b x)ᶜ 0 hz

theorem isOpen_region {x : X} (hp : pole ∈ cut a b x) : IsOpen (region a b x) := by
  rw [region_eq hp]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (((isClosed_cut x).preimage continuous_pt).isOpen_compl.connectedComponentIn)

theorem measurableSet_good (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} := by
  have hev : ∀ z : Ball, Measurable fun p : X × Maps => p.2 z := fun z =>
    (measurable_eval z).comp measurable_snd
  have htrace : ∀ c : X → Curve, Measurable c → MeasurableSet {x | pole ∈ (c x).trace} := fun c hc =>
    (hc.prodMk (measurable_const (a := pole))) IGBlueprint.Lib.N5_3.measurable_tracePoint
  have hpole : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1} :=
    measurable_fst ((htrace a ha).union (htrace b hb))
  have h0 : MeasurableSet {p : X × Maps | p.2 (clamp 0) = pt 0} :=
    hev _ (measurableSet_singleton _)
  have hmiss : MeasurableSet {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} := by
    have h : ∀ c : X → Curve, Measurable c → ∀ n : ℕ, MeasurableSet {p : X × Maps |
        ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)) = 0} := by
      intro c hc n
      have hsub : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.closedBall_subset_closedBall
          (sub_le_self _ (by positivity)) z.2
      have hcl : Continuous fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z := by
        have : (fun z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) => clamp z) =
            fun z => ⟨z, hsub z⟩ := funext fun z => Subtype.ext (clamp_of_mem (hsub z))
        rw [this]
        exact continuous_subtype_val.subtype_mk _
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1) =>
          dist (p.2 (clamp k.1)) ((c p.1).run (k.2 : ℝ)))
        (fun p => (p.2.continuous.comp (hcl.comp continuous_fst)).dist
          ((continuous_run (c p.1)).comp (continuous_subtype_val.comp continuous_snd)))
        (fun k => (hev _).dist (measurable_run.comp ((hc.comp measurable_fst).prodMk
          (measurable_const (a := (k.2 : ℝ)))))) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} =
        ⋂ n : ℕ, ({p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((a p.1).run (k.2 : ℝ)) = 0}ᶜ ∩
          {p : X × Maps | ∃ k : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) × Icc (0:ℝ) 1,
            dist (p.2 (clamp k.1)) ((b p.1).run (k.2 : ℝ)) = 0}ᶜ) := by
      ext p
      simp only [mem_iInter, mem_inter_iff, mem_compl_iff]
      constructor
      · intro h n
        have key : ∀ z : Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)), p.2 (clamp z) ∉ cut a b p.1 := by
          intro z
          have hz : ‖(z : ℂ)‖ ≤ 1 - 1 / (n + 1) := mem_closedBall_zero_iff.1 z.2
          have hn : (0:ℝ) < 1 / (n + 1) := by positivity
          have hm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
          exact h _ (by rw [clamp_of_mem hm]; linarith)
        exact ⟨fun ⟨⟨z, t⟩, he⟩ => key z (Or.inl ⟨t, t.2, (dist_eq_zero.1 he).symm⟩),
          fun ⟨⟨z, t⟩, he⟩ => key z (Or.inr ⟨t, t.2, (dist_eq_zero.1 he).symm⟩)⟩
      · intro h z hz hmem
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
        have hzm : (z : ℂ) ∈ Metric.closedBall (0:ℂ) (1 - 1 / (n + 1)) :=
          mem_closedBall_zero_iff.2 (by linarith)
        have hcz : clamp (z : ℂ) = z := Subtype.ext (clamp_of_mem z.2)
        rcases hmem with ⟨t, ht, he⟩ | ⟨t, ht, he⟩
        · exact (h n).1 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
        · exact (h n).2 ⟨(⟨z, hzm⟩, ⟨t, ht⟩), by rw [dist_eq_zero]; simp only [hcz]; exact he.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h a ha n).compl.inter (h b hb n).compl
  have hreg : MeasurableSet {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} := by
    have e : {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1} =
        Prod.fst ⁻¹' {x | pole ∈ cut a b x} ∩ ((Prod.snd ⁻¹' {OnePoint.infty})ᶜ ∩
          {q : X × Sph | value q.2 ∈ connectedComponentIn (flat a b q.1)ᶜ 0}) := by
      ext ⟨x, w⟩
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff]
      refine and_congr_right fun hp => ?_
      show w ∈ region a b x ↔ _
      rw [region_eq hp]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨pt_ne z, hz⟩
      · rintro ⟨hw, h⟩
        exact ⟨value w, h, pt_value hw⟩
    rw [e]
    refine (measurable_fst ((htrace a ha).union (htrace b hb))).inter
      ((measurable_snd (measurableSet_singleton _)).compl.inter ?_)
    exact (measurable_fst.prodMk (measurable_value.comp measurable_snd))
      (measurableSet_component (code_flat ha hb) 0)
  have hedge : MeasurableSet {p : X × Maps | pole ∈ cut a b p.1 ∧
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} := by
    have : Nonempty (Metric.sphere (0:ℂ) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set d := denseSeq (Metric.sphere (0:ℂ) 1) with hd
    have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1}
        = {p : X × Maps | pole ∈ cut a b p.1} ∩ ⋂ i : ℕ,
          ((fun p : X × Maps => (p.1, p.2 (clamp (d i)))) ⁻¹'
            {q : X × Sph | pole ∈ cut a b q.1 ∧ q.2 ∈ region a b q.1})ᶜ := by
      ext p
      simp only [mem_inter_iff, mem_iInter, mem_compl_iff, mem_preimage]
      refine and_congr_right fun hp => ?_
      have hm : ∀ z : Metric.sphere (0:ℂ) 1, (z : ℂ) ∈ Metric.closedBall (0:ℂ) 1 :=
        fun z => Metric.sphere_subset_closedBall z.2
      constructor
      · intro h i hc
        refine h (clamp (d i)) ?_ hc.2
        rw [clamp_of_mem (hm _)]
        exact mem_sphere_zero_iff_norm.1 (d i).2
      · intro h z hz hc
        have hcl : Continuous fun z : Metric.sphere (0:ℂ) 1 => clamp z := by
          have : (fun z : Metric.sphere (0:ℂ) 1 => clamp z) = fun z => ⟨z, hm z⟩ :=
            funext fun z => Subtype.ext (clamp_of_mem (hm z))
          rw [this]
          exact continuous_subtype_val.subtype_mk _
        have ho : IsOpen {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} :=
          (isOpen_region hp).preimage (p.2.continuous.comp hcl)
        have hz' : (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Metric.sphere (0:ℂ) 1) ∈
            {y : Metric.sphere (0:ℂ) 1 | p.2 (clamp y) ∈ region a b p.1} := by
          show p.2 (clamp (z : ℂ)) ∈ region a b p.1
          rwa [show clamp (z : ℂ) = z from Subtype.ext (clamp_of_mem z.2)]
        obtain ⟨i, hi⟩ := (denseRange_denseSeq (Metric.sphere (0:ℂ) 1)).exists_mem_open ho ⟨_, hz'⟩
        exact h i ⟨hp, hi⟩
    rw [e]
    exact hpole.inter (MeasurableSet.iInter fun i =>
      ((measurable_fst.prodMk (hev _)) hreg).compl)
  have hinj : MeasurableSet {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 →
      p.2 z = p.2 w → z = w} := by
    let K : ℕ → Set (Ball × Ball) := fun n => {q | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧
      ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1) ∧ 1 / (n + 1) ≤ dist q.1 q.2}
    have hK : ∀ n, CompactSpace (K n) := fun n => by
      refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
      show IsClosed ({q : Ball × Ball | ‖(q.1 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩
        ({q : Ball × Ball | ‖(q.2 : ℂ)‖ ≤ 1 - 1 / (n + 1)} ∩ {q : Ball × Ball | 1 / (n + 1) ≤ dist q.1 q.2}))
      refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
        (isClosed_le continuous_const continuous_dist))
      · exact (continuous_subtype_val.comp continuous_fst).norm
      · exact (continuous_subtype_val.comp continuous_snd).norm
    have h : ∀ n, MeasurableSet {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0} := fun n => by
      have := hK n
      exact measurableSet_exists_zero
        (g := fun (p : X × Maps) (q : K n) => dist (p.2 q.1.1) (p.2 q.1.2))
        (fun p => (p.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (p.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun q => (hev _).dist (hev _)) (fun _ _ => dist_nonneg)
    have e : {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} =
        ⋂ n : ℕ, {p : X × Maps | ∃ q : K n, dist (p.2 q.1.1) (p.2 q.1.2) = 0}ᶜ := by
      ext p
      simp only [mem_iInter, mem_compl_iff]
      constructor
      · rintro h n ⟨⟨⟨z, w⟩, hz, hw, hd⟩, he⟩
        have hn : (0:ℝ) < 1 / (n + 1) := by positivity
        have := h z w (by dsimp only at hz; linarith) (by dsimp only at hw; linarith) (dist_eq_zero.1 he)
        subst this
        dsimp only at hd
        rw [dist_self] at hd
        linarith
      · intro h z w hz hw he
        by_contra hne
        have hpos : 0 < min (min (1 - ‖(z : ℂ)‖) (1 - ‖(w : ℂ)‖)) (dist z w) :=
          lt_min (lt_min (sub_pos.2 hz) (sub_pos.2 hw)) (dist_pos.2 hne)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        have h1 := hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))
        have h2 := hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))
        have h3 := hn.le.trans (min_le_right _ _)
        exact h n ⟨⟨(z, w), show _ ∧ _ ∧ _ from ⟨by linarith, by linarith, h3⟩⟩, dist_eq_zero.2 he⟩
    rw [e]
    exact MeasurableSet.iInter fun n => (h n).compl
  have hholo : MeasurableSet {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
      ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} := by
    have h : ∀ (i : Disc) (m : ℕ) (l : List (ℚ × ℚ)),
        MeasurableSet {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      intro i m l
      have e : {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} =
          ⋂ z ∈ pts i, {f : Maps | ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
        ext f
        simp only [mem_iInter]
        exact Iff.rfl
      rw [e]
      exact MeasurableSet.biInter (pts_countable i) fun z _ =>
        measurableSet_le ((measurable_fval _).sub_const _).norm measurable_const
    have e : {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} =
        ⋂ i : Disc, ⋂ _ : GACross.disc i ⊆ Metric.ball 0 1, ⋂ m : ℕ, ⋃ l : List (ℚ × ℚ),
          Prod.snd ⁻¹' {f : Maps | ∀ z ∈ pts i, ‖fval f z - poly l z‖ ≤ 1 / (m + 1)} := by
      ext p
      simp only [mem_iInter, mem_iUnion, mem_preimage]
      exact Iff.rfl
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun l => measurable_snd (h i m l)
  have hderiv : MeasurableSet {p : X × Maps | ∃ d : ℂ,
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
    set h : ℕ → Maps → ℂ := fun n f => ((n : ℂ) + 2) * fval f (1 / ((n : ℂ) + 2)) with hh
    have hm : ∀ n, Measurable (h n) := fun n => (measurable_fval _).const_mul _
    have hex : MeasurableSet {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} :=
      measurableSet_exists_tendsto hm
    have hlim : Measurable fun f : Maps => limUnder atTop fun n => h n f :=
      (MeasureTheory.StronglyMeasurable.limUnder fun n => (hm n).stronglyMeasurable).measurable
    have e : {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧ 0 < d.re ∧ d.im = 0} =
        {f : Maps | ∃ c, Tendsto (fun n => h n f) atTop (𝓝 c)} ∩
          {f | 0 < (limUnder atTop fun n => h n f).re ∧ (limUnder atTop fun n => h n f).im = 0} := by
      ext f
      constructor
      · rintro ⟨d, hd, h1, h2⟩
        refine ⟨⟨d, hd⟩, ?_⟩
        show 0 < (limUnder atTop fun n => h n f).re ∧ _
        rw [hd.limUnder_eq]
        exact ⟨h1, h2⟩
      · rintro ⟨⟨c, hc⟩, h1⟩
        have h1' : 0 < c.re ∧ c.im = 0 := by
          have := h1
          rw [mem_setOf_eq, hc.limUnder_eq] at this
          exact this
        exact ⟨c, hc, h1'⟩
    have key : MeasurableSet {f : Maps | ∃ d : ℂ, Tendsto (fun n => h n f) atTop (𝓝 d) ∧
        0 < d.re ∧ d.im = 0} := by
      rw [e]
      exact hex.inter ((measurableSet_lt measurable_const (Complex.measurable_re.comp hlim)).inter
        (measurableSet_eq_fun (Complex.measurable_im.comp hlim) measurable_const))
    exact measurable_snd key
  have e : {p : X × Maps | pole ∈ cut a b p.1 ∧ DiskGood a b p.1 p.2} =
      {p : X × Maps | p.2 (clamp 0) = pt 0} ∩
      {p : X × Maps | ∀ z : Ball, ‖(z : ℂ)‖ < 1 → p.2 z ∉ cut a b p.1} ∩
      {p : X × Maps | pole ∈ cut a b p.1 ∧ ∀ z : Ball, ‖(z : ℂ)‖ = 1 → p.2 z ∉ region a b p.1} ∩
      {p : X × Maps | ∀ z w : Ball, ‖(z : ℂ)‖ < 1 → ‖(w : ℂ)‖ < 1 → p.2 z = p.2 w → z = w} ∩
      {p : X × Maps | ∀ i : Disc, GACross.disc i ⊆ Metric.ball 0 1 → ∀ m : ℕ,
        ∃ l : List (ℚ × ℚ), ∀ z ∈ pts i, ‖fval p.2 z - poly l z‖ ≤ 1 / (m + 1)} ∩
      {p : X × Maps | ∃ d : ℂ,
        Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval p.2 (1 / ((n : ℂ) + 2))) atTop (𝓝 d) ∧
          0 < d.re ∧ d.im = 0} := by
    ext p
    exact ⟨fun ⟨hp, g⟩ => ⟨⟨⟨⟨⟨g.zero, g.miss⟩, hp, g.edge⟩, g.inj⟩, g.holo⟩, g.deriv⟩,
      fun ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ => ⟨h3.1, ⟨h1, h2, h3.2, h4, h5, h6⟩⟩⟩
  rw [e]
  exact ((((h0.inter hmiss).inter hedge).inter hinj).inter hholo).inter hderiv

end

end IGBlueprint.Piece.GADisk

end GA_Disk

section GA_Ring
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GARing

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

variable {X : Type*} [MeasurableSpace X] {a b c : X → Curve} {s : X → ℝ}

/-! ### The disc chart -/

theorem continuousOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    ContinuousOn (fval f) (ball 0 1) := by
  intro z hz
  have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem hzc]
    exact mem_ball_zero_iff.1 hz
  have hcl : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_id.congr fun w => (Subtype.ext (clamp_of_mem w.2)).symm
  have hc : ContinuousAt clamp z :=
    hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hv : ContinuousAt value (f (clamp z)) := by
    revert hfin
    induction f (clamp z) using OnePoint.rec with
    | infty => exact fun h => (h rfl).elim
    | coe w =>
      intro _
      rw [OnePoint.continuousAt_coe]
      exact continuous_id.continuousAt
  have h2 : ContinuousAt (fun w => f (clamp w)) z :=
    ContinuousAt.comp (x := z) (g := fun w => f w) (f := clamp) f.continuous.continuousAt hc
  exact (ContinuousAt.comp (x := z) (g := value) (f := fun w => f (clamp w)) hv h2).continuousWithinAt

theorem differentiableOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    DifferentiableOn ℂ (fval f) (ball 0 1) := by
  intro z0 hz0
  rw [mem_ball_zero_iff] at hz0
  -- a rational disc around `z0` inside the unit disc
  set e := (1 - ‖z0‖) / 4 with he
  have he0 : 0 < e := by
    have := sub_pos.2 hz0
    positivity
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show z0.re - e / 2 < z0.re + e / 2 by linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show z0.im - e / 2 < z0.im + e / 2 by linarith)
  obtain ⟨ρ, hρa, hρb⟩ := exists_rat_btwn (show e < 2 * e by linarith)
  set i : Disc := ((q1, q2), ρ) with hi
  have hd : dist z0 (centre i) < e := by
    have h1 : |(z0 - centre i).re| < e / 2 := by
      have : (z0 - centre i).re = z0.re - q1 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    have h2 : |(z0 - centre i).im| < e / 2 := by
      have : (z0 - centre i).im = z0.im - q2 := by simp [centre, hi]
      rw [this, abs_lt]
      constructor <;> linarith
    rw [dist_eq_norm]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)
  have hsub : GACross.disc i ⊆ ball 0 1 := by
    intro w hw
    rw [GACross.disc, mem_closedBall] at hw
    rw [mem_ball_zero_iff]
    have h1 := dist_triangle w (centre i) z0
    rw [dist_comm (centre i)] at h1
    have h2 := norm_le_norm_add_norm_sub' w z0
    rw [← dist_eq_norm] at h2
    have h3 : (i.2 : ℝ) < 2 * e := hρb
    have h4 : 4 * e = 1 - ‖z0‖ := by rw [he]; ring
    linarith
  have hin : inner i ∈ 𝓝 z0 := isOpen_ball.mem_nhds (mem_ball.2 (hd.trans hρa))
  have hid : inner i ⊆ GACross.disc i := ball_subset_closedBall
  choose l hl using fun m : ℕ => hf.holo i hsub m
  have hbound : ∀ m, ∀ w ∈ GACross.disc i, ‖fval f w - poly (l m) w‖ ≤ 1 / (m + 1) := by
    intro m w hw
    have hcont : Continuous fun v : GACross.disc i => ‖fval f v - poly (l m) v‖ :=
      ((((continuousOn_fval hp hf).mono hsub).comp_continuous continuous_subtype_val fun v => v.2).sub
        ((continuous_poly _).comp continuous_subtype_val)).norm
    have hcl : IsClosed {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} :=
      isClosed_le hcont continuous_const
    have : (⟨w, hw⟩ : GACross.disc i) ∈ closure (pts i) := pts_dense i _
    have hsubp : pts i ⊆ {v : GACross.disc i | ‖fval f v - poly (l m) v‖ ≤ 1 / (m + 1)} := fun v hv =>
      hl m v hv
    have h2 := closure_minimal hsubp hcl this
    exact h2
  have hu : TendstoUniformlyOn (fun m => poly (l m)) (fval f) atTop (inner i) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with m hm w hw
    rw [dist_eq_norm]
    refine (hbound m w (hid hw)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hpoly : ∀ l, Differentiable ℂ (poly l) := by
    intro l
    induction l with
    | nil => exact differentiable_const 0
    | cons q l ih => exact (differentiable_const _).add (differentiable_id.mul ih)
  have := hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun m => (hpoly (l m)).differentiableOn) isOpen_ball
  exact (this.differentiableAt hin).differentiableWithinAt

theorem injOn_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    InjOn (fval f) (ball 0 1) := by
  intro z hz w hw h
  have hcz : (clamp z : ℂ) = z := clamp_of_mem (ball_subset_closedBall hz)
  have hcw : (clamp w : ℂ) = w := clamp_of_mem (ball_subset_closedBall hw)
  have hfin : ∀ v : Ball, ‖(v : ℂ)‖ < 1 → f v ≠ pole := fun v hv h => hf.miss v hv (h ▸ hp)
  have h1 : ‖(clamp z : ℂ)‖ < 1 := by rw [hcz]; exact mem_ball_zero_iff.1 hz
  have h2 : ‖(clamp w : ℂ)‖ < 1 := by rw [hcw]; exact mem_ball_zero_iff.1 hw
  have hv : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    induction p using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe p =>
      induction q using OnePoint.rec with
      | infty => exact (hq rfl).elim
      | coe q => exact congrArg _ h
  have := hf.inj _ _ h1 h2 (hv _ _ (hfin _ h1) (hfin _ h2) h)
  rw [← hcz, ← hcw, this]

theorem pt_fval {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : pt (fval f z) = f (clamp z) := by
  have hfin : f (clamp z) ≠ pole := by
    intro h
    refine hf.miss (clamp z) ?_ (h ▸ hp)
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  unfold fval
  revert hfin
  induction f (clamp z) using OnePoint.rec with
  | infty => exact fun h => (h rfl).elim
  | coe w => exact fun _ => rfl

/-- The chart maps the open disc onto the component of `0`. -/
theorem image_disc {x : X} {f : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f) :
    pt '' (fval f '' ball 0 1) = region a b x := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hopen : IsOpen (pt '' (fval f '' ball 0 1)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _
      (isOpen_image_of_injOn isOpen_ball (differentiableOn_fval hp hf) (injOn_fval hp hf) isOpen_ball
        Subset.rfl)
  have himg : pt '' (fval f '' ball 0 1) = (fun z => f (clamp z)) '' ball 0 1 := by
    rw [image_image]
    exact image_congr fun z hz => pt_fval hp hf hz
  have hconn : IsPreconnected (pt '' (fval f '' ball 0 1)) :=
    (((convex_ball (0 : ℂ) 1).isPreconnected.image _ (continuousOn_fval hp hf)).image _
      continuous_pt.continuousOn)
  have hcut : pt '' (fval f '' ball 0 1) ⊆ (cut a b x)ᶜ := by
    rw [himg]
    rintro _ ⟨z, hz, rfl⟩
    refine hf.miss _ ?_
    rw [clamp_of_mem (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  have h00 : pt 0 ∈ pt '' (fval f '' ball 0 1) := by
    rw [himg]
    exact ⟨0, h0, hf.zero⟩
  have hsub : pt '' (fval f '' ball 0 1) ⊆ region a b x := hconn.subset_connectedComponentIn h00 hcut
  refine Subset.antisymm hsub ?_
  have hreg : IsPreconnected (region a b x) := isPreconnected_connectedComponentIn
  refine hreg.subset_of_closure_inter_subset hopen ⟨pt 0, hsub h00, h00⟩ ?_
  rintro y ⟨hy, hyr⟩
  have hK : IsCompact (range fun w : Ball => f w) := isCompact_range f.continuous
  have hcl : closure (pt '' (fval f '' ball 0 1)) ⊆ range fun w : Ball => f w := by
    refine closure_minimal ?_ hK.isClosed
    rw [himg]
    rintro _ ⟨z, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨w, rfl⟩ := hcl hy
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  rcases hw1.lt_or_eq with h | h
  · rw [himg]
    refine ⟨w, mem_ball_zero_iff.2 h, ?_⟩
    exact congrArg f (Subtype.ext (clamp_of_mem w.2))
  · exact absurd hyr (hf.edge w h)

/-- The normalized chart is unique. -/
theorem diskGood_unique {x : X} {f g : Maps} (hp : pole ∈ cut a b x) (hf : DiskGood a b x f)
    (hg : DiskGood a b x g) : f = g := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz : ∀ h : Maps, DiskGood a b x h → fval h 0 = 0 := by
    intro h hh
    unfold fval
    rw [hh.zero]
    rfl
  have himg : fval f '' ball 0 1 = fval g '' ball 0 1 :=
    (image_injective.2 OnePoint.coe_injective) ((image_disc hp hf).trans (image_disc hp hg).symm)
  have key : ∀ f g : Maps, DiskGood a b x f → DiskGood a b x g → fval f '' ball 0 1 = fval g '' ball 0 1 →
      ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ MapsTo h (ball 0 1) (ball 0 1) ∧ h 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, fval g (h z) = fval f z := by
    intro f g hf hg himg
    refine ⟨fun z => Function.invFunOn (fval g) (ball 0 1) (fval f z), ?_, ?_, ?_, ?_⟩
    · exact (differentiableOn_invFunOn isOpen_ball (differentiableOn_fval hp hg) (injOn_fval hp hg)).comp
        (differentiableOn_fval hp hf) fun z hz => by
          have := mem_image_of_mem (fval f) hz
          rwa [himg] at this
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_mem h1
    · show Function.invFunOn (fval g) (ball 0 1) (fval f 0) = 0
      have h1 := (injOn_fval hp hg).leftInvOn_invFunOn h0
      rw [hz g hg] at h1
      rwa [hz f hf]
    · intro z hz
      have h1 := mem_image_of_mem (fval f) hz
      rw [himg] at h1
      exact Function.invFunOn_eq h1
  obtain ⟨h, hhd, hhm, hh0, hhe⟩ := key f g hf hg himg
  obtain ⟨k, hkd, hkm, hk0, hke⟩ := key g f hg hf himg.symm
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := fun z hz =>
    injOn_fval hp hf (hkm (hhm hz)) hz (by rw [hke _ (hhm hz), hhe z hz])
  have hle : ∀ (h : ℂ → ℂ), DifferentiableOn ℂ h (ball 0 1) → MapsTo h (ball 0 1) (ball 0 1) → h 0 = 0 →
      ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun h hd hm h0 z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) h0 (mem_ball_zero_iff.1 hz)
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle h hhd hhm hh0 z hz) (by simpa [hkh z hz] using hle k hkd hkm hk0 _ (hhm hz))
  have hq : DifferentiableOn ℂ (dslope h 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).2 hhd
  have hslope : ∀ z : ℂ, z ≠ 0 → dslope h 0 z = h z / z := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq1 : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → ‖dslope h 0 z‖ = 1 := fun z hz hz0 => by
    rw [hslope z hz0, norm_div, heq z hz, div_self (norm_ne_zero_iff.2 hz0)]
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmax : ∀ z ∈ ball (0 : ℂ) 1, ‖dslope h 0 z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same]
      have := Complex.norm_deriv_le_div_of_mapsTo_ball hhd
        (by rw [hh0]; exact hhm.mono_right ball_subset_closedBall) one_pos
      simpa using this
    · exact (hq1 z hz hz0).le
  have hconst : EqOn (dslope h 0) (Function.const ℂ (dslope h 0 (1 / 2))) (ball 0 1) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hq hhalf
      (fun z hz => by
        simp only [Function.comp, mem_setOf_eq, hq1 _ hhalf hhalf0]
        exact hmax z hz)
  set u := dslope h 0 (1 / 2) with hu
  have hu1 : ‖u‖ = 1 := hq1 _ hhalf hhalf0
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hhu : ∀ z ∈ ball (0 : ℂ) 1, h z = u * z := by
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0, hh0, mul_zero]
    have := hconst hz
    rw [hslope z hz0, Function.const_apply] at this
    rwa [div_eq_iff hz0] at this
  -- the derivatives at 0 are positive
  obtain ⟨d, hd, hdre, hdim⟩ := hf.deriv
  obtain ⟨d', hd', hdre', hdim'⟩ := hg.deriv
  have hdq : ∀ (f : Maps), DiskGood a b x f → ∀ v : ℂ, v ≠ 0 →
      Tendsto (fun n : ℕ => ((n : ℂ) + 2) * fval f (v * (1 / ((n : ℂ) + 2)))) atTop
        (𝓝 (v * deriv (fval f) 0)) := by
    intro f hf v hv
    have hD : HasDerivAt (fval f) (deriv (fval f) 0) 0 :=
      ((differentiableOn_fval hp hf).differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have ht : Tendsto (fun n : ℕ => v * (1 / ((n : ℂ) + 2))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝 0) := by
          refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
          push_cast
          ring_nf
        simpa using h1.const_mul v
      · have : ((n : ℂ) + 2) ≠ 0 := by
          have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          exact_mod_cast this
        exact mul_ne_zero hv (one_div_ne_zero this)
    have := (hD.tendsto_slope.comp ht).const_mul v
    refine this.congr fun n => ?_
    have h2 : ((n : ℂ) + 2) ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      exact_mod_cast this
    simp only [Function.comp, slope_def_field, hz f hf, sub_zero]
    field_simp
  have hdD : d = deriv (fval f) 0 := by
    have := hdq f hf 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd this
  have hdD' : d' = deriv (fval g) 0 := by
    have := hdq g hg 1 one_ne_zero
    simp only [one_mul] at this
    exact tendsto_nhds_unique hd' this
  have hdd : d = u * d' := by
    rw [hdD']
    refine tendsto_nhds_unique hd ((hdq g hg u hu0).congr fun n => ?_)
    have hm : (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, norm_one]
      have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
        have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
        rw [h, Complex.norm_natCast]
        push_cast
        ring
      rw [this, div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rw [← hhu _ hm, hhe _ hm]
  have hu_eq : u = 1 := by
    have hdr : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
    have hdr' : d' = (d'.re : ℂ) := Complex.ext (by simp) (by simp [hdim'])
    have hnorm : d.re = d'.re := by
      have := congrArg norm hdd
      rw [norm_mul, hu1, one_mul, hdr, hdr', Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hdre.le, Real.norm_of_nonneg hdre'.le] at this
      exact this
    have hd0 : d' ≠ 0 := fun h => by rw [h] at hdre'; simp at hdre'
    have : d = d' := by rw [hdr, hdr', hnorm]
    rw [this] at hdd
    exact mul_right_cancel₀ hd0 (by rw [one_mul]; exact hdd.symm)
  have hball : ∀ z ∈ ball (0 : ℂ) 1, f (clamp z) = g (clamp z) := by
    intro z hz
    have : fval f z = fval g z := by rw [← hhe z hz, hhu z hz, hu_eq, one_mul]
    rw [← pt_fval hp hf hz, ← pt_fval hp hg hz, this]
  have hdense : Dense {w : Ball | ‖(w : ℂ)‖ < 1} := by
    rw [Metric.dense_iff]
    intro w r hr
    have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    set t := min (r / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht1 : t ≤ r / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    have hn : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ = (1 - t) * ‖(w : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hlt : ‖((1 - t : ℝ) : ℂ) * (w : ℂ)‖ < 1 := by
      rw [hn]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) hw) (by linarith)
    refine ⟨⟨((1 - t : ℝ) : ℂ) * (w : ℂ), mem_closedBall_zero_iff.2 hlt.le⟩, ?_, hlt⟩
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have : ((1 - t : ℝ) : ℂ) * (w : ℂ) - w = -((t : ℂ) * w) := by push_cast; ring
    rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ht0.le hw) (by linarith)
  refine ContinuousMap.ext fun w => ?_
  have := Continuous.ext_on hdense f.continuous g.continuous (fun w hw => by
    have h := hball w (mem_ball_zero_iff.2 hw)
    have e : clamp (w : ℂ) = w := Subtype.ext (clamp_of_mem w.2)
    rwa [e] at h)
  exact congrFun this w

/-! ### The code of the ring map -/

/-- The ring of modulus `s` in the coordinates `(−log|z| / s, z / |z|)`. -/
abbrev Dom := Ioo (0 : ℝ) 1 × Circle
abbrev Code := C(Dom, ℂ)

instance : MeasurableSpace Code := borel Code
instance : BorelSpace Code := ⟨rfl⟩

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

theorem code_standard : StandardBorelSpace Code := by
  infer_instance

def proj (u : ℝ) : Ioo (0 : ℝ) 1 :=
  open Classical in
  if h : u ∈ Ioo (0 : ℝ) 1 then ⟨u, h⟩ else ⟨1 / 2, by norm_num, by norm_num⟩

theorem proj_of_mem {u : ℝ} (h : u ∈ Ioo (0 : ℝ) 1) : (proj u : ℝ) = u := by
  unfold proj
  rw [dif_pos h]

/-- The point of the code domain of a point of the ring of modulus `s`. -/
def place (s : ℝ) (z : ℂ) : Dom := (proj (-Real.log ‖z‖ / s), Circle.exp z.arg)

def kfun (κ : Code) (s : ℝ) (z : ℂ) : ℂ := κ (place s z)

/-- The function on the strip. -/
def sfun (κ : Code) (s : ℝ) (w : ℂ) : ℂ := κ (proj (1 - w.re / s), Circle.exp w.im)

theorem circle_arg {z : ℂ} (hz : z ≠ 0) : ((Circle.exp z.arg : Circle) : ℂ) = z / ‖z‖ := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)), Circle.coe_exp, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem mem_ann_iff {s : ℝ} (hs : 0 < s) {z : ℂ} :
    z ∈ ann (Real.exp (-s)) ↔ z ≠ 0 ∧ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1 := by
  have key : z ≠ 0 → (z ∈ ann (Real.exp (-s)) ↔ -Real.log ‖z‖ / s ∈ Ioo (0 : ℝ) 1) := by
    intro hz
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 : Real.exp (-s) < ‖z‖ ↔ -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hn).symm
    have h2 : ‖z‖ < 1 ↔ Real.log ‖z‖ < 0 := (Real.log_neg_iff hn).symm
    show _ ∧ _ ↔ _ ∧ _
    rw [h1, h2, lt_div_iff₀ hs, zero_mul, div_lt_one hs]
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  constructor
  · intro h
    have hz : z ≠ 0 := fun h0 => by
      have := h.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 (Real.exp_pos _).le)
    exact ⟨hz, (key hz).1 h⟩
  · rintro ⟨hz, h⟩
    exact (key hz).2 h

theorem ne_zero_of_mem_ann {s : ℝ} (hs : 0 < s) {z : ℂ} (h : z ∈ ann (Real.exp (-s))) : z ≠ 0 :=
  ((mem_ann_iff hs).1 h).1

/-- The point of the ring with a given code point. -/
def unplace (s : ℝ) (p : Dom) : ℂ := (Real.exp (-s * p.1) : ℂ) * (p.2 : ℂ)

theorem norm_unplace (s : ℝ) (p : Dom) : ‖unplace s p‖ = Real.exp (-s * p.1) := by
  rw [unplace, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem unplace_spec {s : ℝ} (hs : 0 < s) (p : Dom) :
    unplace s p ∈ ann (Real.exp (-s)) ∧ place s (unplace s p) = p := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  have hlog : -Real.log ‖unplace s p‖ / s = p.1 := by
    rw [norm_unplace, Real.log_exp]
    field_simp
  have hne : unplace s p ≠ 0 := norm_pos_iff.1 (by rw [norm_unplace]; exact Real.exp_pos _)
  refine ⟨(mem_ann_iff hs).2 ⟨hne, by rw [hlog]; exact p.1.2⟩, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    show (proj (-Real.log ‖unplace s p‖ / s) : ℝ) = p.1
    rw [hlog, proj_of_mem p.1.2]
  · apply Subtype.ext
    show ((Circle.exp (unplace s p).arg : Circle) : ℂ) = p.2
    rw [circle_arg hne, norm_unplace]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')

theorem unplace_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    unplace s (place s z) = z := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (place s z).1.1 = -Real.log ‖z‖ / s := proj_of_mem h
  have h2 : ((place s z).2 : ℂ) = z / ‖z‖ := circle_arg h0
  unfold unplace
  rw [h1, h2]
  have : -s * (-Real.log ‖z‖ / s) = Real.log ‖z‖ := by field_simp
  rw [this, Real.exp_log hn]
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')

theorem sfun_eq {κ : Code} {s : ℝ} (hs : 0 < s) (w : ℂ) : sfun κ s w = kfun κ s (Complex.exp (w - s)) := by
  have h1 : -Real.log ‖Complex.exp (w - s)‖ / s = 1 - w.re / s := by
    rw [Complex.norm_exp, Real.log_exp, Complex.sub_re, Complex.ofReal_re]
    field_simp
    ring
  have h2 : Circle.exp (Complex.exp (w - s)).arg = Circle.exp w.im := by
    apply Subtype.ext
    rw [circle_arg (Complex.exp_ne_zero _), Circle.coe_exp, eq_comm, eq_div_iff
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))), Complex.norm_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    refine Complex.ext ?_ ?_ <;> simp
  unfold sfun kfun place
  rw [h1, h2]

/-- The place of a point of the ring is continuous in the modulus and the point. -/
theorem continuousAt_place {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z ∈ ann (Real.exp (-s))) :
    ContinuousAt (fun q : ℝ × ℂ => place q.1 q.2) (s, z) := by
  obtain ⟨h0, h⟩ := (mem_ann_iff hs).1 hz
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ContinuousAt (fun q : ℝ × ℂ => -Real.log ‖q.2‖ / q.1) (s, z) :=
    ((continuousAt_snd.norm.log hn).neg).div continuousAt_fst hs.ne'
  have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 (s, z), -Real.log ‖q.2‖ / q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ≠ 0 :=
    (hu.eventually (isOpen_Ioo.mem_nhds h)).and (continuousAt_snd.eventually_ne h0)
  refine ContinuousAt.prodMk ?_ ?_
  · rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    refine hu.congr (hev.mono fun q hq => ?_)
    exact (proj_of_mem hq.1).symm
  · refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have : ContinuousAt (fun q : ℝ × ℂ => q.2 / (‖q.2‖ : ℂ)) (s, z) :=
      continuousAt_snd.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd.norm)
        (Complex.ofReal_ne_zero.2 hn)
    refine this.congr (hev.mono fun q hq => ?_)
    exact (circle_arg hq.2).symm

/-- The codes of holomorphic functions form a closed set. -/
theorem measurableSet_holo :
    MeasurableSet {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))} := by
  set T : Set (Ioi (0 : ℝ) × Code) := {q | DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-(q.1 : ℝ))))}
    with hT
  have hclosed : IsClosed T := by
    refine IsSeqClosed.isClosed fun q q0 hq hlim => ?_
    have hs0 : (0 : ℝ) < q0.1 := q0.1.2
    have hs : Tendsto (fun n => ((q n).1 : ℝ)) atTop (𝓝 q0.1) :=
      (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)
    have hκ : Tendsto (fun n => (q n).2) atTop (𝓝 q0.2) := (continuous_snd.tendsto _).comp hlim
    intro z0 hz0
    -- a closed disc around `z0` in all the rings
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 (isOpen_ann (Real.exp (-(q0.1 : ℝ)))) z0 hz0
    set W := ball z0 (r / 2) with hW
    have hWsub : W ⊆ ann (Real.exp (-(q0.1 : ℝ))) := (ball_subset_ball (by linarith)).trans hrb
    have hev : ∀ᶠ n in atTop, W ⊆ ann (Real.exp (-((q n).1 : ℝ))) := by
      have hC : closedBall z0 (r / 2) ⊆ ann (Real.exp (-(q0.1 : ℝ))) :=
        (closedBall_subset_ball (by linarith)).trans hrb
      have hne : (closedBall z0 (r / 2)).Nonempty := ⟨z0, mem_closedBall_self (by linarith)⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall z0 (r / 2)).exists_isMinOn hne continuous_norm.continuousOn
      have h1 : ∀ᶠ n in atTop, Real.exp (-((q n).1 : ℝ)) < ‖m‖ :=
        ((Real.continuous_exp.tendsto _).comp hs.neg).eventually (gt_mem_nhds (hC hm).1)
      refine h1.mono fun n hn w hw => ?_
      have hw' := ball_subset_closedBall hw
      exact ⟨hn.trans_le (hmin hw'), (hC hw').2⟩
    have hunif : TendstoLocallyUniformlyOn (fun n => kfun (q n).2 (q n).1) (kfun q0.2 q0.1) atTop W := by
      rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
      intro x hx
      have hxA := hWsub hx
      have hev2 : Continuous fun p : Code × Dom => p.1 p.2 := continuous_eval
      have hG : ContinuousAt (fun p : (ℝ × Code) × ℂ => p.1.2 (place p.1.1 p.2)) (((q0.1 : ℝ), q0.2), x) := by
        have h1 : ContinuousAt (fun p : (ℝ × Code) × ℂ => place p.1.1 p.2) (((q0.1 : ℝ), q0.2), x) :=
          ContinuousAt.comp (x := (((q0.1 : ℝ), q0.2), x)) (g := fun q : ℝ × ℂ => place q.1 q.2)
            (f := fun p : (ℝ × Code) × ℂ => (p.1.1, p.2)) (continuousAt_place hs0 hxA)
            ((continuousAt_fst.fst).prodMk continuousAt_snd)
        exact hev2.continuousAt.comp ((continuousAt_fst.snd).prodMk h1)
      have hA : Tendsto (fun p : ℕ × ℂ => ((((q p.1).1 : ℝ), (q p.1).2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        ((hs.prodMk_nhds hκ).comp tendsto_fst).prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      have hB : Tendsto (fun p : ℕ × ℂ => (((q0.1 : ℝ), q0.2), p.2)) (atTop ×ˢ 𝓝[W] x)
          (𝓝 (((q0.1 : ℝ), q0.2), x)) :=
        tendsto_const_nhds.prodMk_nhds (tendsto_snd.mono_right nhdsWithin_le_nhds)
      exact ((hG.tendsto.comp hB).prodMk_nhds (hG.tendsto.comp hA)).mono_right (nhds_le_uniformity _)
    have hd : DifferentiableOn ℂ (kfun q0.2 q0.1) W :=
      hunif.differentiableOn (hev.mono fun n hn => (hq n).mono hn) isOpen_ball
    exact (hd.differentiableAt (ball_mem_nhds _ (half_pos hr))).differentiableWithinAt
  have himg : {q : ℝ × Code | 0 < q.1 ∧ DifferentiableOn ℂ (kfun q.2 q.1) (ann (Real.exp (-q.1)))}
      = (fun q : Ioi (0 : ℝ) × Code => ((q.1 : ℝ), q.2)) '' T := by
    ext q
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨(⟨q.1, h0⟩, q.2), h, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1.2, hp⟩
  rw [himg]
  exact (((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap MeasurableEmbedding.id).measurableSet_image).2
    hclosed.measurableSet

/-! ### The conditions on the ring map -/

/-- The closest point of the closed disc. -/
def ret (z : ℂ) : Ball :=
  ⟨z / (max 1 ‖z‖ : ℝ), by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _⟩

theorem continuous_ret : Continuous ret := by
  refine Continuous.subtype_mk (continuous_id.div ?_ fun z => ?_) _
  · exact Complex.continuous_ofReal.comp (continuous_const.max continuous_norm)
  · exact Complex.ofReal_ne_zero.2 (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem ret_of_mem {z : ℂ} (h : ‖z‖ ≤ 1) : (ret z : ℂ) = z := by
  show z / (max 1 ‖z‖ : ℝ) = z
  rw [max_eq_left h]
  simp

def dense : Set Dom := Classical.choose (exists_countable_dense Dom)

theorem dense_countable : dense.Countable := (Classical.choose_spec (exists_countable_dense Dom)).1

theorem dense_dense : Dense dense := (Classical.choose_spec (exists_countable_dense Dom)).2

/-- The code of a normalized map of the ring of modulus `s x` onto the region of the chart `f` without the curve
`c x`. -/
structure AnnGood (c : X → Curve) (s : X → ℝ) (x : X) (f : Maps) (κ : Code) : Prop where
  pos : 0 < s x
  apart : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ (c x).trace
  holo : DifferentiableOn ℂ (kfun κ (s x)) (ann (Real.exp (-s x)))
  inj : Function.Injective κ
  maps : ∀ p, ‖κ p‖ < 1 ∧ f (ret (κ p)) ∉ (c x).trace
  outer : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖κ p‖
  inner : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
    infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)
  base : ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
    ‖κ p - 1‖ ≤ 1 / (m + 1)
  arc : ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
    1 / (m + 1) ≤ ‖κ p - 1‖

theorem of_dense {U : Set Dom} (hU : IsOpen U) {T : Set Dom} (hT : IsClosed T) (h : ∀ p ∈ dense, p ∈ U → p ∈ T)
    {p : Dom} (hp : p ∈ U) : p ∈ T :=
  closure_minimal (fun q hq => h q hq.2 hq.1) hT (dense_dense.open_subset_closure_inter hU hp)

theorem trace_compact (d : Curve) : IsCompact d.trace ∧ d.trace.Nonempty := by
  constructor
  · have : d.trace = range d.rep := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, by simp [Curve.run, ht]⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, by simp [Curve.run, t.2]⟩
    rw [this]
    exact isCompact_range d.rep.continuous
  · exact ⟨d.run 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The set of disc points which the chart sends to the third curve. -/
def K (c : X → Curve) (x : X) (f : Maps) : Set ℂ := {z | z ∈ closedBall (0 : ℂ) 1 ∧ f (clamp z) ∈ (c x).trace}

theorem K_eq (c : X → Curve) (x : X) (f : Maps) :
    K c x f = Subtype.val '' ((fun w : Ball => f w) ⁻¹' (c x).trace) := by
  have e : ∀ w : Ball, clamp (w : ℂ) = w := fun w => Subtype.ext (clamp_of_mem w.2)
  ext z
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    have := e ⟨z, hz⟩
    simp only at this
    rwa [this] at h
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, by rw [e]; exact hw⟩

theorem isCompact_K (c : X → Curve) (x : X) (f : Maps) : IsCompact (K c x f) := by
  rw [K_eq]
  exact (((trace_compact (c x)).1.isClosed.preimage f.continuous).isCompact).image continuous_subtype_val

theorem ringGood {x : X} {f : Maps} {κ : Code} (h : AnnGood c s x f κ) :
    ∃ ρ < 1, (∀ p ∈ K c x f, ‖p‖ ≤ ρ) ∧ RingGood (K c x f) (Real.exp (-s x)) (kfun κ (s x)) := by
  have hs := h.pos
  set r := Real.exp (-s x) with hr
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hKb : ∃ ρ < 1, ∀ p ∈ K c x f, ‖p‖ ≤ ρ := by
    rcases (K c x f).eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, by simp [he]⟩
    obtain ⟨m, hm, hmax⟩ := (isCompact_K c x f).exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖m‖, lt_of_le_of_ne (mem_closedBall_zero_iff.1 hm.1) fun h1 => ?_, fun p hp => hmax hp⟩
    refine h.apart (clamp m) ?_ hm.2
    rw [clamp_of_mem hm.1]
    exact h1
  obtain ⟨ρ, hρ, hKρ⟩ := hKb
  refine ⟨ρ, hρ, hKρ, ?_⟩
  have hplace : ∀ z ∈ ann r, place (s x) z = (proj (-Real.log ‖z‖ / s x), Circle.exp z.arg) := fun _ _ => rfl
  have hu : ∀ z ∈ ann r, ((place (s x) z).1 : ℝ) = -Real.log ‖z‖ / s x := fun z hz =>
    proj_of_mem ((mem_ann_iff hs).1 hz).2
  -- near the outer edge the first coordinate is small
  have hsmall : ∀ t : ℝ, 0 < t → ∀ z ∈ ann r, Real.exp (-(s x * t)) < ‖z‖ → ((place (s x) z).1 : ℝ) < t := by
    intro t ht z hz h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have := (Real.lt_log_iff_exp_lt hz0).2 h1
    rw [hu z hz, div_lt_iff₀ hs, mul_comm t]
    linarith
  have hδ : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-(s x * t)) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by have := mul_pos hs ht; linarith))
  have hcirc : ∀ z0 : ℂ, z0 ≠ 0 → ‖z0‖ = 1 →
      Tendsto (fun z => ((Circle.exp z.arg : Circle) : ℂ)) (𝓝 z0) (𝓝 z0) := by
    intro z0 h0 h1
    have hc : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) z0 :=
      continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuousAt_id.norm)
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
    have hv : z0 / (‖z0‖ : ℂ) = z0 := by rw [h1]; simp
    have ht : Tendsto (fun z : ℂ => z / (‖z‖ : ℂ)) (𝓝 z0) (𝓝 z0) := by
      have := hc.tendsto
      rwa [hv] at this
    exact ht.congr' ((eventually_ne_nhds h0).mono fun z hz => (circle_arg hz).symm)
  refine ⟨h.holo, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw he
    have := h.inj he
    rw [← unplace_place hs hz, ← unplace_place hs hw, this]
  · intro z hz
    obtain ⟨h1, h2⟩ := h.maps (place (s x) z)
    refine ⟨mem_ball_zero_iff.2 h1, fun hK => h2 ?_⟩
    have e : ret (κ (place (s x) z)) = clamp (κ (place (s x) z)) := by
      apply Subtype.ext
      rw [ret_of_mem h1.le, clamp_of_mem (mem_closedBall_zero_iff.2 h1.le)]
    rw [e]
    exact hK.2
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.outer m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    refine ⟨_, hδ _ hn0, fun z hz h1 => ?_⟩
    rw [sub_sub_cancel] at h1
    have h2 := hsmall _ hn0 z hz h1
    have := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2)}) (T := {p | 1 - 1 / (m + 1) ≤ ‖κ p‖})
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const κ.continuous.norm) hn h2
    exact lt_of_lt_of_le (by linarith) this
  · intro ε hε
    have hKc : ∃ η > 0, ∀ w : Ball, infDist (f w) (c x).trace < η → ∃ p ∈ K c x f, ‖(w : ℂ) - p‖ < ε := by
      set C : Set Ball := {w | ∀ p ∈ K c x f, ε ≤ ‖(w : ℂ) - p‖} with hC
      have hCc : IsClosed C := by
        have : C = ⋂ p ∈ K c x f, {w : Ball | ε ≤ ‖(w : ℂ) - p‖} := by
          ext w
          simp [hC]
        rw [this]
        exact isClosed_biInter fun p _ =>
          isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
      have hg : Continuous fun w : Ball => infDist (f w) (c x).trace := (continuous_infDist_pt _).comp f.continuous
      rcases C.eq_empty_or_nonempty with he | hne
      · refine ⟨1, one_pos, fun w _ => ?_⟩
        have : w ∉ C := by rw [he]; exact notMem_empty _
        simpa [hC] using this
      obtain ⟨m, hm, hmin⟩ := hCc.isCompact.exists_isMinOn hne hg.continuousOn
      have hpos : 0 < infDist (f m) (c x).trace := by
        refine ((trace_compact (c x)).1.isClosed.notMem_iff_infDist_pos (trace_compact (c x)).2).1 fun hmt => ?_
        have hmK : (m : ℂ) ∈ K c x f := by
          refine ⟨m.2, ?_⟩
          have e : clamp (m : ℂ) = m := Subtype.ext (clamp_of_mem m.2)
          rwa [e]
        have := hm _ hmK
        simp at this
        linarith
      refine ⟨_, hpos, fun w hw => ?_⟩
      have : w ∉ C := fun hwC => absurd hw (not_lt.2 (hmin hwC))
      simpa [hC] using this
    obtain ⟨η, hη, hKη⟩ := hKc
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
    obtain ⟨n, hn⟩ := h.inner m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hn1 : (1 : ℝ) / (n + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hd : 0 < Real.exp (-(s x * (1 - 1 / (n + 2)))) - r := by
      refine sub_pos.2 (Real.exp_lt_exp.2 ?_)
      have : s x * (1 - 1 / (n + 2)) < s x * 1 := mul_lt_mul_of_pos_left (by linarith) hs
      linarith
    refine ⟨_, hd, fun z hz h1 => ?_⟩
    rw [add_sub_cancel] at h1
    have hz0 := norm_pos_iff.2 (ne_zero_of_mem_ann hs hz)
    have h2 : 1 - 1 / (n + 2) < ((place (s x) z).1 : ℝ) := by
      have := (Real.log_lt_iff_lt_exp hz0).2 h1
      rw [hu z hz, lt_div_iff₀ hs, mul_comm]
      linarith
    have h3 := of_dense (U := {p : Dom | 1 - 1 / (n + 2) < (p.1 : ℝ)})
      (T := {p | infDist (f (ret (κ p))) (c x).trace ≤ 1 / (m + 1)})
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      (isClosed_le ((continuous_infDist_pt _).comp (f.continuous.comp (continuous_ret.comp κ.continuous)))
        continuous_const) hn h2
    have h4 := (h.maps (place (s x) z)).1
    obtain ⟨p, hp, hpd⟩ := hKη (ret (κ (place (s x) z))) (lt_of_le_of_lt h3 hm)
    rw [ret_of_mem h4.le] at hpd
    exact ⟨p, hp, hpd⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := h.base m
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h1 : ∀ᶠ z in 𝓝 (1 : ℂ), Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖(1 : ℂ)‖
      rw [norm_one]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 (1 : ℂ), ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ < 1 / (n + 2) := by
      have := Metric.tendsto_nhds.1 (hcirc 1 one_ne_zero norm_one) _ hn0
      simpa only [dist_eq_norm] using this
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin] with z hz hzA
    have h3 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2)})
      (T := {p | ‖κ p - 1‖ ≤ 1 / (m + 1)})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm continuous_const))
      (isClosed_le (κ.continuous.sub continuous_const).norm continuous_const)
      (fun p hp h => hn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt h3 hm
  · intro c0 hc0 hne ht
    have hc00 : c0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc0]; exact one_ne_zero)
    have hd : 0 < ‖c0 - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
    have hj2 : (1 : ℝ) / (j + 2) < ‖c0 - 1‖ :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj
    obtain ⟨m, n, hmn⟩ := h.arc j
    have hn0 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have hm0 : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hne' : (𝓝[{z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}] c0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro ε hε
      set t := min (ε / 2) ((1 - r) / 2) with htt
      have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
      have ht1 : t ≤ ε / 2 := min_le_left _ _
      have ht2 : t ≤ (1 - r) / 2 := min_le_right _ _
      have hr0 : 0 < r := Real.exp_pos _
      have hn1 : ‖((1 - t : ℝ) : ℂ) * c0‖ = 1 - t := by
        rw [norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine ⟨((1 - t : ℝ) : ℂ) * c0, ⟨by rw [hn1]; linarith, by rw [hn1]; linarith⟩, ?_⟩
      have : c0 - ((1 - t : ℝ) : ℂ) * c0 = (t : ℂ) * c0 := by push_cast; ring
      rw [dist_eq_norm, this, norm_mul, hc0, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      linarith
    have h1 : ∀ᶠ z in 𝓝 c0, Real.exp (-(s x * (1 / (n + 2)))) < ‖z‖ := by
      refine continuous_norm.continuousAt.eventually (lt_mem_nhds ?_)
      show _ < ‖c0‖
      rw [hc0]
      exact sub_pos.1 (hδ _ hn0)
    have h2 : ∀ᶠ z in 𝓝 c0, 1 / (j + 2) < ‖((Circle.exp z.arg : Circle) : ℂ) - 1‖ :=
      ((hcirc c0 hc00 hc0).sub_const 1).norm.eventually (lt_mem_nhds hj2)
    have h3 : ∀ᶠ z in 𝓝[ann r] c0, ‖kfun κ (s x) z - 1‖ < 1 / (m + 1) := by
      have := Metric.tendsto_nhds.1 ht _ hm0
      simpa only [dist_eq_norm] using this
    obtain ⟨z, ⟨hz, hzA⟩, hz3⟩ :=
      (((eventually_nhdsWithin_of_eventually_nhds (h1.and h2)).and self_mem_nhdsWithin).and h3).exists
    have h4 := of_dense (U := {p : Dom | (p.1 : ℝ) < 1 / (n + 2) ∧ 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖})
      (T := {p | 1 / (m + 1) ≤ ‖κ p - 1‖})
      ((isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const ((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm))
      (isClosed_le continuous_const (κ.continuous.sub continuous_const).norm)
      (fun p hp h => hmn p hp h.1 h.2) (p := place (s x) z) ⟨hsmall _ hn0 z hzA hz.1, hz.2⟩
    exact absurd hz3 (not_lt.2 h4)

theorem annGood_unique {x : X} {f : Maps} {κ κ' : Code} (h : AnnGood c s x f κ) (h' : AnnGood c s x f κ') :
    κ = κ' := by
  obtain ⟨ρ, hρ, hKρ, hr⟩ := ringGood h
  obtain ⟨-, -, -, hr'⟩ := ringGood h'
  have hs := h.pos
  have he := hr.unique (isCompact_K c x f).isClosed hρ hKρ (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by linarith)) hr'
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨hm, hp⟩ := unplace_spec hs p
  have := he hm
  simpa only [kfun, hp] using this

/-! ### Measurability -/

theorem measurable_dist_trace {Y : Type*} [MeasurableSpace Y] {d : Y → Curve} (hd : Measurable d) {g : Y → Sph}
    (hg : Measurable g) : Measurable fun y => infDist (g y) (d y).trace := by
  set t : ℕ → unitInterval := denseSeq unitInterval with ht
  have he : ∀ y, infDist (g y) (d y).trace = ⨅ n, dist (g y) ((d y).run (t n)) := by
    intro y
    have hcont : Continuous fun u : unitInterval => (d y).run u := by
      have : (fun u : unitInterval => (d y).run u) = (d y).rep := funext fun u => by simp [Curve.run, u.2]
      rw [this]
      exact (d y).rep.continuous
    have hbdd : BddBelow (range fun n => dist (g y) ((d y).run (t n))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem ⟨_, (t n).2, rfl⟩) ?_
    refine (le_infDist (trace_compact (d y)).2).2 fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hw
    have hcl : IsClosed {u : unitInterval | (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run u)} :=
      isClosed_le continuous_const (continuous_const.dist hcont)
    have key : ∀ v : unitInterval, (⨅ n, dist (g y) ((d y).run (t n))) ≤ dist (g y) ((d y).run v) := by
      intro v
      exact (denseRange_denseSeq unitInterval).induction_on v hcl fun n => ciInf_le hbdd n
    exact key ⟨u, hu⟩
  simp only [he]
  exact Measurable.iInf fun n => hg.dist
    (measurable_run.comp (hd.prodMk (measurable_const (a := (t n : ℝ)))))

variable (a b c s) in
/-- The graph of the two maps. -/
def Graph : Set (X × Maps × Code) :=
  {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1 ∧ AnnGood c s q.1 q.2.1 q.2.2}

theorem measurableSet_graph (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) (hs : Measurable s) :
    MeasurableSet (Graph a b c s) := by
  have : CompleteSpace Sph := complete_of_compact
  have := maps_standard
  have hf : Measurable fun q : X × Maps × Code => q.2.1 := measurable_snd.fst
  have hκ : Measurable fun q : X × Maps × Code => q.2.2 := measurable_snd.snd
  have hdisk : MeasurableSet {q : X × Maps × Code | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} :=
    (measurable_fst.prodMk hf) (measurableSet_good ha hb)
  have hκp : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.2 p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hκ
  have hfw : Measurable fun q : Maps × Ball => q.1 q.2 := continuous_eval.measurable
  have hfr : ∀ p : Dom, Measurable fun q : X × Maps × Code => q.2.1 (ret (q.2.2 p)) := fun p =>
    hfw.comp (hf.prodMk (continuous_ret.measurable.comp (hκp p)))
  have hcx : Measurable fun q : X × Maps × Code => c q.1 := hc.comp measurable_fst
  have hdist : ∀ p : Dom, Measurable fun q : X × Maps × Code =>
      infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace := fun p => measurable_dist_trace hcx (hfr p)
  have hsx : Measurable fun q : X × Maps × Code => s q.1 := hs.comp measurable_fst
  have hapart : MeasurableSet {q : X × Maps × Code |
      ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} := by
    set S : Set Ball := {z | ‖(z : ℂ)‖ = 1} with hS
    have : CompactSpace S := isCompact_iff_compactSpace.1
      (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := S)
      (g := fun q z => infDist (q.2.1 (z : Ball)) (c q.1).trace)
      (fun q => (continuous_infDist_pt _).comp (q.2.1.continuous.comp continuous_subtype_val))
      (fun z => measurable_dist_trace hcx
        ((ContinuousEvalConst.continuous_eval_const (z : Ball)).measurable.comp hf))
      (fun _ _ => infDist_nonneg)
    refine (congrArg MeasurableSet ?_).mp hz.compl
    ext q
    have hm : ∀ z : Ball, infDist (q.2.1 z) (c q.1).trace = 0 ↔ q.2.1 z ∈ (c q.1).trace := fun z =>
      ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
    simp only [mem_compl_iff, mem_setOf_eq, not_exists, hm]
    exact ⟨fun h z hz => h ⟨z, hz⟩, fun h z => h z z.2⟩
  have hholo : MeasurableSet {q : X × Maps × Code |
      0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} :=
    (hsx.prodMk hκ) measurableSet_holo
  have hcompact : ∀ n : ℕ, IsCompact {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} := by
    intro n
    have h1 : IsCompact (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3)) : Set (Ioo (0 : ℝ) 1)) := by
      refine Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc fun u hu => ?_
      have h0 : (0 : ℝ) < 1 / (n + 3) := by positivity
      rw [Subtype.range_coe]
      exact ⟨h0.trans_le hu.1, lt_of_le_of_lt hu.2 (by linarith)⟩
    have : {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}
        = (Subtype.val ⁻¹' Icc (1 / ((n : ℝ) + 3)) (1 - 1 / (n + 3))) ×ˢ univ := by
      ext p
      simp
    rw [this]
    exact h1.prod isCompact_univ
  have hcover : ∀ p : Dom, ∀ᶠ n : ℕ in atTop, (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) := by
    intro p
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 2).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
      push_cast
      ring_nf
    filter_upwards [h.eventually (gt_mem_nhds p.1.2.1),
      h.eventually (gt_mem_nhds (sub_pos.2 p.1.2.2))] with n h1 h2
    exact ⟨h1.le, by linarith⟩
  have hinj : MeasurableSet {q : X × Maps × Code | Function.Injective q.2.2} := by
    have hpair : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ pp : Dom × Dom,
        ((pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2) ∧
        q.2.2 pp.1 = q.2.2 pp.2} := by
      intro n
      set P : Set (Dom × Dom) := {pp | (pp.1.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
          (pp.2.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧ 1 / (n + 1) ≤ dist pp.1 pp.2} with hP
      have : CompactSpace P := by
        refine isCompact_iff_compactSpace.1 ?_
        have : P = ({p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} ×ˢ
            {p : Dom | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))}) ∩ {pp | 1 / (n + 1) ≤ dist pp.1 pp.2} := by
          ext pp
          simp [hP, and_assoc]
        rw [this]
        exact ((hcompact n).prod (hcompact n)).inter_right (isClosed_le continuous_const continuous_dist)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q pp => dist (q.2.2 (pp : Dom × Dom).1) (q.2.2 (pp : Dom × Dom).2))
        (fun q => (q.2.2.continuous.comp (continuous_fst.comp continuous_subtype_val)).dist
          (q.2.2.continuous.comp (continuous_snd.comp continuous_subtype_val)))
        (fun pp => (hκp _).dist (hκp _)) (fun _ _ => dist_nonneg)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      simp only [mem_setOf_eq, dist_eq_zero]
      exact ⟨fun ⟨pp, h⟩ => ⟨pp.1, pp.2, h⟩, fun ⟨pp, h1, h2⟩ => ⟨⟨pp, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hpair).compl
    ext q
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists, not_and]
    constructor
    · intro h p p' he
      by_contra hne
      have hd : 0 < dist p p' := dist_pos.2 hne
      have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) ≤ dist p p' :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)).mono fun _ h => h.le
      obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and ((hcover p).and (hcover p'))).exists
      exact h n (p, p') ⟨hn2, hn3, hn1⟩ he
    · intro h n pp hpp he
      have := h he
      rw [this, dist_self] at hpp
      exact absurd hpp.2.2 (not_le.2 (by positivity))
  have hmaps : MeasurableSet {q : X × Maps × Code |
      ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} := by
    have hbad : ∀ n : ℕ, MeasurableSet {q : X × Maps × Code | ∃ p : Dom,
        (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3)) ∧
        max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0} := by
      intro n
      set P : Set Dom := {p | (p.1 : ℝ) ∈ Icc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))} with hP
      have : CompactSpace P := isCompact_iff_compactSpace.1 (hcompact n)
      have hz := measurableSet_exists_zero (X := X × Maps × Code) (K := P)
        (g := fun q p => max 0 (min (1 - ‖q.2.2 (p : Dom)‖)
          (infDist (q.2.1 (ret (q.2.2 (p : Dom)))) (c q.1).trace)))
        (fun q => continuous_const.max ((continuous_const.sub
          (q.2.2.continuous.comp continuous_subtype_val).norm).min ((continuous_infDist_pt _).comp
          (q.2.1.continuous.comp (continuous_ret.comp (q.2.2.continuous.comp continuous_subtype_val))))))
        (fun p => measurable_const.max ((measurable_const.sub (hκp _).norm).min (hdist _)))
        (fun _ _ => le_max_left _ _)
      refine (congrArg MeasurableSet ?_).mp hz
      ext q
      exact ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨p, h1, h2⟩ => ⟨⟨p, h1⟩, h2⟩⟩
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iUnion hbad).compl
    ext q
    have key : ∀ p : Dom, max 0 (min (1 - ‖q.2.2 p‖) (infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace)) = 0 ↔
        ¬(‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace) := by
      intro p
      have hm : infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace = 0 ↔ q.2.1 (ret (q.2.2 p)) ∈ (c q.1).trace :=
        ((trace_compact (c q.1)).1.isClosed.mem_iff_infDist_zero (trace_compact (c q.1)).2).symm
      rw [max_eq_left_iff, min_le_iff, sub_nonpos, not_and_or, not_lt, not_not, ← hm]
      exact or_congr Iff.rfl ⟨fun h => le_antisymm h infDist_nonneg, fun h => h.le⟩
    simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, not_exists]
    constructor
    · intro h p
      obtain ⟨n, hn⟩ := (hcover p).exists
      by_contra hb
      exact h n p ⟨hn, (key p).2 hb⟩
    · intro h n p hm
      exact (key p).1 hm.2 (h p)
  have hD : ∀ {P : Dom → Set (X × Maps × Code)}, (∀ p, MeasurableSet (P p)) →
      MeasurableSet {q | ∀ p ∈ dense, q ∈ P p} := by
    intro P hP
    have : {q | ∀ p ∈ dense, q ∈ P p} = ⋂ p ∈ dense, P p := by
      ext q
      simp
    rw [this]
    exact MeasurableSet.biInter dense_countable fun p _ => hP p
  have himp : ∀ (A : Prop) (P : X × Maps × Code → Prop), MeasurableSet {q | P q} →
      MeasurableSet {q | A → P q} := by
    intro A P hP
    by_cases h : A
    · simpa [h] using hP
    · simp [h]
  have houter : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖})
        (fun p => himp _ _ (measurableSet_le measurable_const (hκp p).norm)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hinner : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | 1 - 1 / (n + 2) < (p.1 : ℝ) → infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)})
        (fun p => himp _ _ (measurableSet_le (hdist p) measurable_const)))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have hbase : MeasurableSet {q : X × Maps × Code |
      ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) → ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)})
        (fun p => himp _ _ (himp _ _ (measurableSet_le ((hκp p).sub measurable_const).norm measurable_const))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have harc : MeasurableSet {q : X × Maps × Code |
      ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    refine (congrArg MeasurableSet ?_).mp (MeasurableSet.iInter fun j : ℕ => MeasurableSet.iUnion fun m : ℕ => MeasurableSet.iUnion fun n : ℕ =>
      hD (P := fun p => {q : X × Maps × Code | (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ → 1 / (m + 1) ≤ ‖q.2.2 p - 1‖})
        (fun p => himp _ _ (himp _ _ (measurableSet_le measurable_const ((hκp p).sub measurable_const).norm))))
    ext q
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq]
  have e : Graph a b c s =
      {q | pole ∈ cut a b q.1 ∧ DiskGood a b q.1 q.2.1} ∩
      {q | ∀ z : Ball, ‖(z : ℂ)‖ = 1 → q.2.1 z ∉ (c q.1).trace} ∩
      {q | 0 < s q.1 ∧ DifferentiableOn ℂ (kfun q.2.2 (s q.1)) (ann (Real.exp (-s q.1)))} ∩
      {q | Function.Injective q.2.2} ∩
      {q | ∀ p, ‖q.2.2 p‖ < 1 ∧ q.2.1 (ret (q.2.2 p)) ∉ (c q.1).trace} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 - 1 / (m + 1) ≤ ‖q.2.2 p‖} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, 1 - 1 / (n + 2) < (p.1 : ℝ) →
        infDist (q.2.1 (ret (q.2.2 p))) (c q.1).trace ≤ 1 / (m + 1)} ∩
      {q | ∀ m : ℕ, ∃ n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → ‖(p.2 : ℂ) - 1‖ < 1 / (n + 2) →
        ‖q.2.2 p - 1‖ ≤ 1 / (m + 1)} ∩
      {q | ∀ j : ℕ, ∃ m n : ℕ, ∀ p ∈ dense, (p.1 : ℝ) < 1 / (n + 2) → 1 / (j + 2) < ‖(p.2 : ℂ) - 1‖ →
        1 / (m + 1) ≤ ‖q.2.2 p - 1‖} := by
    ext q
    simp only [Graph, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3.apart⟩, ⟨h3.pos, h3.holo⟩⟩, h3.inj⟩, h3.maps⟩, h3.outer⟩, h3.inner⟩, h3.base⟩,
        h3.arc⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
      exact ⟨h1, h2, ⟨h4, h3, h5, h6, h7, h8, h9, h10, h11⟩⟩
  rw [e]
  exact ((((((((hdisk.inter hapart).inter hholo).inter hinj).inter hmaps).inter houter).inter hinner).inter
    hbase).inter harc)

/-- The right edge of the ring map depends measurably on the curves and the modulus. -/
theorem exists_edge_code [StandardBorelSpace X] (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hs : Measurable s) : ∃ θ : X × ℝ → ℝ, Measurable θ ∧ ∀ x (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s →
      ∀ y, θ (x, y) = N79_1Edge.edgeApprox (sfun κ (s x)) (s x) y := by
  have := maps_standard
  have := code_standard
  have hG := measurableSet_graph ha hb hc hs
  have : StandardBorelSpace (Graph a b c s) := hG.standardBorel
  have hinj : Function.Injective fun q : Graph a b c s => q.1.1 := by
    rintro ⟨⟨x, f, κ⟩, h⟩ ⟨⟨x', f', κ'⟩, h'⟩ he
    have hx : x = x' := he
    subst hx
    have hf := diskGood_unique h.1 h.2.1 h'.2.1
    subst hf
    have hk := annGood_unique h.2.2 h'.2.2
    subst hk
    rfl
  have hemb : MeasurableEmbedding fun q : Graph a b c s => q.1.1 :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hinj
  have hprod := hemb.prodMap (MeasurableEmbedding.id : MeasurableEmbedding (id : ℝ → ℝ))
  have hE : Measurable fun q : Graph a b c s × ℝ =>
      N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2 := by
    have hsx : Measurable fun q : Graph a b c s × ℝ => s q.1.1.1 :=
      hs.comp (measurable_fst.comp (measurable_subtype_coe.comp measurable_fst))
    have hκ : Measurable fun q : Graph a b c s × ℝ => q.1.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_subtype_coe.comp measurable_fst))
    have hF : ∀ w : Graph a b c s × ℝ → ℂ, Measurable w →
        Measurable fun q => sfun q.1.1.2.2 (s q.1.1.1) (w q) := by
      intro w hw
      have hev : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
      have hproj : Measurable proj := by
        classical
        have h := Measurable.dite (s := Ioo (0 : ℝ) 1) (f := fun u : Ioo (0 : ℝ) 1 => u)
          (g := fun _ : ((Ioo (0 : ℝ) 1)ᶜ : Set ℝ) => (⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1))
          measurable_id measurable_const measurableSet_Ioo
        unfold proj
        convert h
      exact hev.comp (hκ.prodMk ((hproj.comp (measurable_const.sub ((Complex.measurable_re.comp hw).div hsx))).prodMk
        (Circle.exp.continuous.measurable.comp (Complex.measurable_im.comp hw))))
    have hbase : ∀ m : ℕ, Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) m : ℂ) := fun m =>
      Complex.measurable_ofReal.comp (hsx.mul_const _)
    have hL : ∀ (m : ℕ) (w : Graph a b c s × ℝ → ℂ), Measurable w →
        Measurable fun q => N79_1Edge.Lsum (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) (w q) m := by
      intro m w hw
      unfold N79_1Edge.Lsum
      refine (Complex.measurable_log.comp (hF _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
      exact Complex.measurable_log.comp
        ((hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))).div
          (hF _ ((hbase m).add (measurable_const.mul (hw.sub (hbase m))))))
    unfold N79_1Edge.edgeApprox
    refine (StronglyMeasurable.limUnder fun n => ?_).measurable
    have hw : Measurable fun q : Graph a b c s × ℝ => (N79_1Edge.base (s q.1.1.1) n : ℂ) + q.2 * Complex.I :=
      (hbase n).add ((Complex.measurable_ofReal.comp measurable_snd).mul_const _)
    exact (Complex.measurable_im.comp
      (StronglyMeasurable.limUnder fun m => (hL m _ hw).stronglyMeasurable).measurable).stronglyMeasurable
  refine ⟨Function.extend (Prod.map (fun q : Graph a b c s => q.1.1) id)
    (fun q => N79_1Edge.edgeApprox (sfun q.1.1.2.2 (s q.1.1.1)) (s q.1.1.1) q.2) (fun _ => 0),
    hprod.measurable_extend hE measurable_const, fun x f κ h y => ?_⟩
  exact hprod.injective.extend_apply _ _ (⟨(x, f, κ), h⟩, y)

end

end IGBlueprint.Piece.GARing

end GA_Ring

section GA_Marked
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAMarked

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Piece.GACross
  IGBlueprint.Piece.GADisk IGBlueprint.Lib.N79_1Ring IGBlueprint.Piece.GARing IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

attribute [local instance] sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

noncomputable section

/-- Rational polynomials approximate any polynomial on the closed unit disc. -/
theorem exists_poly_sum (n : ℕ) : ∀ (u : ℕ → ℂ) (ε : ℝ), 0 < ε → ∃ l : List (ℚ × ℚ),
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k ∈ Finset.range n, z ^ k * u k - poly l z‖ ≤ ε := by
  induction n with
  | zero => exact fun u ε hε => ⟨[], fun z _ => by simpa [poly] using hε.le⟩
  | succ n ih =>
    intro u ε hε
    obtain ⟨l, hl⟩ := ih (fun k => u (k + 1)) (ε / 2) (half_pos hε)
    obtain ⟨q1, h1a, h1b⟩ := exists_rat_btwn (show (u 0).re - ε / 4 < (u 0).re + ε / 4 by linarith)
    obtain ⟨q2, h2a, h2b⟩ := exists_rat_btwn (show (u 0).im - ε / 4 < (u 0).im + ε / 4 by linarith)
    refine ⟨(q1, q2) :: l, fun z hz => ?_⟩
    set c : ℂ := ((q1 : ℝ) : ℂ) + ((q2 : ℝ) : ℂ) * Complex.I with hc
    have h0 : ‖u 0 - c‖ ≤ ε / 2 := by
      have h1 : |(u 0 - c).re| ≤ ε / 4 := by
        have : (u 0 - c).re = (u 0).re - q1 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      have h2 : |(u 0 - c).im| ≤ ε / 4 := by
        have : (u 0 - c).im = (u 0).im - q2 := by simp [hc]
        rw [this, abs_le]
        constructor <;> linarith
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    have hs : ∑ k ∈ Finset.range (n + 1), z ^ k * u k - poly ((q1, q2) :: l) z
        = (u 0 - c) + z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z) := by
      rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
      have : ∑ k ∈ Finset.range n, z ^ (k + 1) * u (k + 1)
          = ∑ k ∈ Finset.range n, z * (z ^ k * u (k + 1)) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [this, poly, pow_zero, one_mul, hc]
      ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    have : ‖z * (∑ k ∈ Finset.range n, z ^ k * u (k + 1) - poly l z)‖ ≤ ε / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (hl z hz)
    linarith

/-- A function holomorphic in the unit disc is a limit of rational polynomials on each smaller closed disc. -/
theorem exists_poly_approx {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) {C : Set ℂ} (hC : IsCompact C)
    (hCb : C ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : ∃ l : List (ℚ × ℚ), ∀ z ∈ C, ‖g z - poly l z‖ ≤ ε := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], by simp⟩
  obtain ⟨z1, hz1, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  have h1 : ‖z1‖ < 1 := mem_ball_zero_iff.1 (hCb hz1)
  set ρ : NNReal := ⟨(‖z1‖ + 1) / 2, by positivity⟩ with hρ
  set ρ' : NNReal := ⟨(‖z1‖ + 3) / 4, by positivity⟩ with hρ'
  have hρv : (ρ : ℝ) = (‖z1‖ + 1) / 2 := rfl
  have hρv' : (ρ' : ℝ) = (‖z1‖ + 3) / 4 := rfl
  have hlt : ρ < ρ' := by
    rw [← NNReal.coe_lt_coe, hρv, hρv']
    linarith
  have hρ0 : 0 < ρ' := by
    rw [← NNReal.coe_pos, hρv']
    positivity
  have hd : DifferentiableOn ℂ g (closedBall 0 ρ') :=
    hg.mono fun z hz => by
      rw [mem_closedBall_zero_iff, hρv'] at hz
      rw [mem_ball_zero_iff]
      linarith
  have hp := hd.hasFPowerSeriesOnBall hρ0
  set p := cauchyPowerSeries g 0 ρ' with hpd
  have hu := hp.tendstoUniformlyOn (r' := ρ) (ENNReal.coe_lt_coe.2 hlt)
  have hev := Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨l, hl⟩ := exists_poly_sum n p.coeff (ε / 2) (half_pos hε)
  refine ⟨l, fun z hz => ?_⟩
  have hzn : ‖z‖ ≤ ‖z1‖ := hmax hz
  have hzb : z ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, hρv]
    linarith
  have h2 := hn z hzb
  rw [zero_add, dist_eq_norm] at h2
  have h3 : p.partialSum n z = ∑ k ∈ Finset.range n, z ^ k * p.coeff k := by
    unfold FormalMultilinearSeries.partialSum
    exact Finset.sum_congr rfl fun k _ => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  rw [h3] at h2
  have h4 := hl z (hzn.trans h1.le)
  have := norm_sub_le_norm_sub_add_norm_sub (g z) (∑ k ∈ Finset.range n, z ^ k * p.coeff k) (poly l z)
  linarith

/-- A continuous bijection of the ring onto the disc without a compact set, holomorphic and tending to 1 at 1,
sends the outer edge to the circle and the inner edge to the compact set. -/
theorem edges {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKb : K ⊆ ball 0 1) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ann r)) (hi : InjOn k (ann r))
    (him : k '' ann r = ball 0 1 \ K) (hbase : Tendsto k (𝓝[ann r] 1) (𝓝 1)) :
    (∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε := by
  obtain ⟨m, hm, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  have hm1 : ‖m‖ < 1 := mem_ball_zero_iff.1 (hKb hm)
  set g := Function.invFunOn k (ann r) with hg
  have hgc : ContinuousOn g (ball 0 1 \ K) :=
    him ▸ (differentiableOn_invFunOn (isOpen_ann r) hk hi).continuousOn
  have hgk : ∀ z ∈ ann r, g (k z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hcomp : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ ball 0 1 \ K → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ z ∈ ann r, k z ∈ Q → z ∈ mid r δ := by
    intro Q hQ hQs δ₀ hδ₀
    have hc : IsCompact (g '' Q) := hQ.image_of_continuousOn (hgc.mono hQs)
    have hsub : g '' Q ⊆ ann r := by
      rintro _ ⟨w, hw, rfl⟩
      have : w ∈ k '' ann r := him ▸ hQs hw
      exact Function.invFunOn_mem this
    obtain ⟨δ, hδ, hle, h⟩ := subset_mid hr hc hsub hδ₀
    exact ⟨δ, hδ, hle, fun z hz hzQ => h ⟨k z, hzQ, hgk z hz⟩⟩
  have hsplit : ∀ η : ℝ, ‖m‖ < η → η < 1 → ∀ δ₀ > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ z ∈ ann r, 1 - δ < ‖z‖ → η < ‖k z‖) ∧ ∀ z ∈ ann r, ‖z‖ < r + δ → ‖k z‖ < η := by
    intro η hmη hη δ₀ hδ₀
    have hη0 : 0 < η := lt_of_le_of_lt (norm_nonneg _) hmη
    have hS : IsCompact (sphere (0 : ℂ) η) := isCompact_sphere _ _
    have hSs : sphere (0 : ℂ) η ⊆ ball 0 1 \ K := by
      intro w hw
      rw [mem_sphere_zero_iff_norm] at hw
      refine ⟨mem_ball_zero_iff.2 (hw ▸ hη), fun hwK => ?_⟩
      have h1 : ‖w‖ ≤ ‖m‖ := hmax hwK
      linarith
    obtain ⟨δ, hδ, hle, hmid⟩ := hcomp _ hS hSs (min δ₀ ((1 - r) / 3))
      (lt_min hδ₀ (by linarith))
    have hδr : δ ≤ (1 - r) / 3 := hle.trans (min_le_right _ _)
    refine ⟨δ, hδ, hle.trans (min_le_left _ _), ?_⟩
    set Co : Set ℂ := {z | 1 - δ < ‖z‖ ∧ ‖z‖ < 1} with hCo
    set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + δ} with hCi
    have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
    have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
    have hsplit' : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ann r → (∀ z ∈ S, z ∉ mid r δ) →
        (∀ z ∈ S, ‖k z‖ < η) ∨ ∀ z ∈ S, η < ‖k z‖ := by
      intro S hS hSA hSm
      have hc : IsPreconnected (k '' S) := hS.image k (hk.continuousOn.mono hSA)
      have hd : Disjoint {w : ℂ | ‖w‖ < η} {w : ℂ | η < ‖w‖} :=
        disjoint_left.2 fun w (h1 : ‖w‖ < η) (h2 : η < ‖w‖) => lt_irrefl _ (h1.trans h2)
      have hcov : k '' S ⊆ {w : ℂ | ‖w‖ < η} ∪ {w : ℂ | η < ‖w‖} := by
        rintro _ ⟨z, hz, rfl⟩
        rcases lt_trichotomy ‖k z‖ η with h | h | h
        · exact Or.inl h
        · exact absurd (hmid z (hSA hz) (mem_sphere_zero_iff_norm.2 h)) (hSm z hz)
        · exact Or.inr h
      rcases hc.subset_or_subset (isOpen_lt continuous_norm continuous_const)
        (isOpen_lt continuous_const continuous_norm) hd hcov with h | h
      · exact Or.inl fun z hz => h ⟨z, hz, rfl⟩
      · exact Or.inr fun z hz => h ⟨z, hz, rfl⟩
    have hout : ∀ z ∈ Co, η < ‖k z‖ := by
      rcases hsplit' Co (isPreconnected_ring (by linarith)) hCoA
        (fun z hz hzm => absurd hz.1 (not_lt.2 hzm.2)) with h | h
      · exfalso
        have := neBot_one hr
        have h1 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
          hbase.norm.eventually (lt_mem_nhds (by rw [norm_one]; exact hη))
        have h2 : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - δ < ‖z‖ :=
          eventually_nhdsWithin_of_eventually_nhds
            (continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1 : ℂ)‖ by rw [norm_one]; linarith)))
        obtain ⟨z, ⟨hz1, hz2⟩, hzA⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
        exact absurd hz1 (not_lt.2 (h z ⟨hz2, hzA.2⟩).le)
      · exact h
    have hin : ∀ z ∈ Ci, ‖k z‖ < η := by
      rcases hsplit' Ci (isPreconnected_ring hr0.le) hCiA
        (fun z hz hzm => absurd hz.2 (not_lt.2 hzm.1)) with h | h
      · exact h
      exfalso
      have hc : IsCompact (k '' mid r δ) :=
        (isCompact_mid r δ hδ).image_of_continuousOn (hk.continuousOn.mono (mid_subset hδ))
      have hsub : ball (0 : ℂ) η \ K ⊆ k '' mid r δ := by
        rintro w ⟨hw, hwK⟩
        rw [mem_ball_zero_iff] at hw
        have : w ∈ k '' ann r := him ▸ ⟨mem_ball_zero_iff.2 (hw.trans hη), hwK⟩
        obtain ⟨z, hz, rfl⟩ := this
        refine ⟨z, ?_, rfl⟩
        by_contra hzm
        have h1 : ¬1 - δ < ‖z‖ := fun h1 => absurd (hout z ⟨h1, hz.2⟩) (not_lt.2 hw.le)
        have h2 : ¬‖z‖ < r + δ := fun h2 => absurd (h z ⟨hz.1, h2⟩) (not_lt.2 hw.le)
        exact hzm ⟨not_lt.1 h2, not_lt.1 h1⟩
      obtain ⟨p, hp, hpmax⟩ := hK.exists_isMaxOn hKne Complex.continuous_re.continuousOn
      have hpη : ‖p‖ < η := lt_of_le_of_lt (hmax hp) hmη
      have hcl : p ∈ closure (ball (0 : ℂ) η \ K) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        set t := min (ε / 2) ((η - ‖p‖) / 2) with ht
        have ht0 : 0 < t := lt_min (half_pos hε) (by linarith)
        have ht1 : t ≤ ε / 2 := min_le_left _ _
        have ht2 : t ≤ (η - ‖p‖) / 2 := min_le_right _ _
        have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
        refine ⟨p + t, ⟨?_, fun hpK => ?_⟩, ?_⟩
        · rw [mem_ball_zero_iff]
          have := norm_add_le p (t : ℂ)
          rw [htn] at this
          linarith
        · have : (p + (t : ℂ)).re ≤ p.re := hpmax hpK
          rw [Complex.add_re, Complex.ofReal_re] at this
          linarith
        · rw [dist_eq_norm, show p - (p + (t : ℂ)) = -(t : ℂ) by ring, norm_neg, htn]
          linarith
      have := closure_minimal hsub hc.isClosed hcl
      obtain ⟨z, hz, rfl⟩ := this
      have : k z ∈ ball 0 1 \ K := him ▸ mem_image_of_mem k (mid_subset hδ hz)
      exact this.2 hp
    exact ⟨fun z hz h => hout z ⟨h, hz.2⟩, fun z hz h => hin z ⟨hz.1, h⟩⟩
  constructor
  · intro ε hε
    set η := max (1 - ε) ((‖m‖ + 1) / 2) with hη
    have h1 : ‖m‖ < η := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : η < 1 := max_lt (by linarith) (by linarith)
    obtain ⟨δ, hδ, -, ho, -⟩ := hsplit η h1 h2 1 one_pos
    exact ⟨δ, hδ, fun z hz h => lt_of_le_of_lt (le_max_left _ _) (ho z hz h)⟩
  · intro ε hε
    set η := (‖m‖ + 1) / 2 with hη
    have h1 : ‖m‖ < η := by rw [hη]; linarith
    have h2 : η < 1 := by rw [hη]; linarith
    set Q : Set ℂ := closedBall 0 η ∩ {w | ∀ p ∈ K, ε ≤ ‖w - p‖} with hQ
    have hQc : IsCompact Q := by
      refine (isCompact_closedBall _ _).inter_right ?_
      have : {w : ℂ | ∀ p ∈ K, ε ≤ ‖w - p‖} = ⋂ p ∈ K, {w : ℂ | ε ≤ ‖w - p‖} := by
        ext w
        simp
      rw [this]
      exact isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    have hQs : Q ⊆ ball 0 1 \ K := by
      rintro w ⟨hw, hwf⟩
      rw [mem_closedBall_zero_iff] at hw
      refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_lt hw h2), fun hwK => ?_⟩
      have := hwf w hwK
      rw [sub_self, norm_zero] at this
      linarith
    obtain ⟨d, hd, -, hmid⟩ := hcomp Q hQc hQs 1 one_pos
    obtain ⟨δ, hδ, hle, -, hin⟩ := hsplit η h1 h2 d hd
    refine ⟨δ, hδ, fun z hz h => ?_⟩
    by_contra hcon
    have hQz : k z ∈ Q := by
      refine ⟨mem_closedBall_zero_iff.2 (hin z hz h).le, fun p hp => ?_⟩
      exact not_lt.1 fun h' => hcon ⟨p, hp, h'⟩
    exact absurd h (not_lt.2 ((add_le_add_right hle r).trans (hmid z hz hQz).1))

theorem edge_congr {F G : ℂ → ℂ} {s : ℝ} (h : EqOn F G (strip s)) (y : ℝ) : edge F s y = edge G s y := by
  have : lift F s = lift G s := by
    unfold lift
    congr 1
    funext ζ
    have : (∀ w ∈ strip s, Complex.exp (ζ w) = F w) = ∀ w ∈ strip s, Complex.exp (ζ w) = G w :=
      propext (forall₂_congr fun w hw => by rw [h hw])
    rw [this]
  unfold edge
  rw [this]

/-- The data of a marked cut give a point of the graph, and the right edge is read from its code. -/
theorem exists_code {X : Type*} (a b c : X → Curve) (s : X → ℝ) (x : X) (D m : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) (hs : 0 < s x)
    (h0 : pt 0 ∈ (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hfill : (connectedComponentIn (c x).traceᶜ pole)ᶜ ⊆ region a b x)
    (hfc : IsCompact (connectedComponentIn (c x).traceᶜ pole)ᶜ)
    (hm : Extended m (pt '' ann (Real.exp (-s x))) (region a b x \ (connectedComponentIn (c x).traceᶜ pole)ᶜ))
    (hbase : Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
      (𝓝[strip (s x)] (s x : ℂ)) (𝓝 1))
    (hfits : ∀ y ∈ Ioo 0 (2 * π), ∃ a' ∈ Ioo 0 (2 * π),
      Tendsto (fun w : ℂ => localCoord (InverseOn D disc) (value (m (pt (Complex.exp (w - s x))))))
        (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 (cis a'))) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Graph a b c s ∧ (∀ w : Ball, f w = D (pt (w : ℂ))) ∧
      (∀ z ∈ ann (Real.exp (-s x)), m (pt z) = f (clamp (kfun κ (s x) z))) ∧
      UniformContinuousOn (kfun κ (s x)) (ann (Real.exp (-s x))) := by
  set r := Real.exp (-s x) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set U := connectedComponentIn (c x).traceᶜ pole with hU
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  have hstub : (c x).trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  obtain ⟨⟨-, -, hmbij, -, hmd⟩, hmcl⟩ := hm
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  -- the ring map in disc coordinates
  set gi := Function.invFunOn g (ball (0 : ℂ) 1) with hgid
  have hgid' : DifferentiableOn ℂ gi R := hgim ▸ differentiableOn_invFunOn isOpen_ball hgd hgi
  have hgi1 : ∀ w ∈ R, gi w ∈ ball (0 : ℂ) 1 ∧ g (gi w) = w := fun w hw => by
    rw [← hgim] at hw
    exact ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩
  set mm : ℂ → ℂ := fun z => value (m (pt z)) with hmm
  set k : ℂ → ℂ := fun z => localCoord (InverseOn D disc) (value (m (pt z))) with hk
  have hmemA : ∀ z ∈ ann r, pt z ∈ pt '' ann r := fun z hz => mem_image_of_mem pt hz
  have hmR : ∀ z ∈ ann r, m (pt z) ∈ region a b x \ Uᶜ := fun z hz => hmbij.mapsTo (hmemA z hz)
  have hptm : ∀ z ∈ ann r, pt (mm z) = m (pt z) := fun z hz => hfinite _ (hmR z hz).1
  have hmmR : ∀ z ∈ ann r, mm z ∈ R := fun z hz => by
    show pt (mm z) ∈ region a b x
    rw [hptm z hz]
    exact (hmR z hz).1
  have hkg : ∀ z ∈ ann r, k z = gi (mm z) := by
    intro z hz
    obtain ⟨hw1, hw2⟩ := hgi1 _ (hmmR z hz)
    have hex : ∃ q, q ∈ disc ∧ D q = m (pt z) :=
      ⟨pt (gi (mm z)), hmemD _ hw1, by rw [← hptg _ hw1, hw2, hptm z hz]⟩
    have hsp : InverseOn D disc (m (pt z)) ∈ disc ∧ D (InverseOn D disc (m (pt z))) = m (pt z) :=
      Classical.epsilon_spec hex
    have he : InverseOn D disc (m (pt z)) = pt (gi (mm z)) :=
      hbij.injOn hsp.1 (hmemD _ hw1) (by rw [hsp.2, ← hptg _ hw1, hw2, hptm z hz])
    show value (InverseOn D disc (pt (mm z))) = gi (mm z)
    rw [hptm z hz, he]
    rfl
  have hkb : ∀ z ∈ ann r, k z ∈ ball (0 : ℂ) 1 := fun z hz => hkg z hz ▸ (hgi1 _ (hmmR z hz)).1
  have hDk : ∀ z ∈ ann r, D (pt (k z)) = m (pt z) := fun z hz => by
    rw [← hptg _ (hkb z hz), hkg z hz, (hgi1 _ (hmmR z hz)).2, hptm z hz]
  have hmmd : DifferentiableOn ℂ mm (ann r) := fun z hz =>
    (hmd z (hmemA z hz) fun h => hpr (h ▸ (hmR z hz).1)).differentiableWithinAt
  have hkd : DifferentiableOn ℂ k (ann r) := (hgid'.comp hmmd hmmR).congr hkg
  have hki : InjOn k (ann r) := by
    intro z hz w hw h
    have : m (pt z) = m (pt w) := by rw [← hDk z hz, ← hDk w hw, h]
    exact OnePoint.coe_injective (hmbij.injOn (hmemA z hz) (hmemA w hw) this)
  set K : Set ℂ := {z | z ∈ ball (0 : ℂ) 1 ∧ D (pt z) ∈ Uᶜ} with hKd
  have hKc : IsCompact K := by
    have h1 : IsCompact (pt ⁻¹' Uᶜ) := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' hfc fun q hq => ?_
      exact ⟨value q, hfinite _ (hfill hq)⟩
    have h2 : K = gi '' (pt ⁻¹' Uᶜ) := by
      ext z
      constructor
      · rintro ⟨hz, hzU⟩
        refine ⟨g z, ?_, hgi.leftInvOn_invFunOn hz⟩
        show pt (g z) ∈ Uᶜ
        rwa [hptg z hz]
      · rintro ⟨w, hw, rfl⟩
        have hwR : w ∈ R := hfill hw
        obtain ⟨h3, h4⟩ := hgi1 w hwR
        refine ⟨h3, ?_⟩
        rw [← hptg _ h3, h4]
        exact hw
    rw [h2]
    exact h1.image_of_continuousOn (hgid'.continuousOn.mono fun w hw => hfill hw)
  have hKne : K.Nonempty := ⟨0, mem_ball_self one_pos, by rw [hD0]; exact h0⟩
  have hKb : K ⊆ ball 0 1 := fun z hz => hz.1
  have hkim : k '' ann r = ball 0 1 \ K := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hkb z hz, fun h => (hmR z hz).2 ?_⟩
      rw [← hDk z hz]
      exact h.2
    · rintro ⟨hw, hwK⟩
      have : D (pt w) ∈ region a b x \ Uᶜ := ⟨hDR w hw, fun h => hwK ⟨hw, h⟩⟩
      obtain ⟨q, ⟨z, hz, rfl⟩, hq⟩ := hmbij.surjOn this
      refine ⟨z, hz, ?_⟩
      have h1 : D (pt (k z)) = D (pt w) := by rw [hDk z hz, hq]
      exact OnePoint.coe_injective (hbij.injOn (hmemD _ (hkb z hz)) (hmemD w hw) h1)
  -- approach to a point of the outer circle
  have hlim : ∀ (y : ℝ) (v : ℂ),
      Tendsto (fun w : ℂ => k (Complex.exp (w - s x))) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) (𝓝 v) →
      Tendsto k (𝓝[ann r] (Complex.exp (y * Complex.I))) (𝓝 v) := by
    intro y v h
    set e := Complex.exp (y * Complex.I) with he
    have he0 : e ≠ 0 := Complex.exp_ne_zero _
    have hen : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    set φ : ℂ → ℂ := fun z => (s x : ℂ) + y * Complex.I + Complex.log (z / e) with hφ
    have hφc : Tendsto φ (𝓝 e) (𝓝 ((s x : ℂ) + y * Complex.I)) := by
      have h1 : ContinuousAt (fun z : ℂ => Complex.log (z / e)) e :=
        (continuousAt_id.div_const e).clog (by rw [id, div_self he0]; exact Complex.one_mem_slitPlane)
      have := (h1.tendsto).const_add ((s x : ℂ) + y * Complex.I)
      rwa [div_self he0, Complex.log_one, add_zero] at this
    have hexp : ∀ z : ℂ, z ≠ 0 → Complex.exp (φ z - s x) = z := by
      intro z hz
      have : φ z - s x = y * Complex.I + Complex.log (z / e) := by rw [hφ]; ring
      rw [this, Complex.exp_add, Complex.exp_log (div_ne_zero hz he0), ← he, mul_div_cancel₀ _ he0]
    have hz0 : ∀ z ∈ ann r, z ≠ 0 := fun z hz => ne_zero_of_mem_ann hs hz
    have hφm : ∀ z ∈ ann r, φ z ∈ strip (s x) := by
      intro z hz
      have h1 : (φ z).re = s x + Real.log ‖z‖ := by
        have : ‖z / e‖ = ‖z‖ := by rw [norm_div, hen, div_one]
        simp [hφ, Complex.log_re, hen]
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 (hz0 z hz)
      have h2 : -s x < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt hzn).2 hz.1
      have h3 : Real.log ‖z‖ < 0 := (Real.log_neg_iff hzn).2 hz.2
      show _ ∈ Ioo 0 (s x)
      rw [h1]
      exact ⟨by linarith, by linarith⟩
    have ht : Tendsto φ (𝓝[ann r] e) (𝓝[strip (s x)] ((s x : ℂ) + y * Complex.I)) :=
      tendsto_nhdsWithin_iff.2 ⟨hφc.mono_left nhdsWithin_le_nhds, mem_of_superset self_mem_nhdsWithin hφm⟩
    refine (h.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
    show k (Complex.exp (φ z - s x)) = k z
    rw [hexp z (hz0 z hz)]
  have hk1 : Tendsto k (𝓝[ann r] 1) (𝓝 1) := by
    have h := hlim 0 1 (by simpa using hbase)
    simpa using h
  obtain ⟨hout, hin⟩ := edges hr0 hr1 hKc hKne hKb hkd hki hkim hk1
  -- the code
  have hun : Continuous (unplace (s x)) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)))).mul (continuous_subtype_val.comp continuous_snd)
  have hunA : ∀ p, unplace (s x) p ∈ ann r := fun p => (unplace_spec hs p).1
  set κ : Code := ⟨fun p => k (unplace (s x) p), hkd.continuousOn.comp_continuous hun hunA⟩ with hκ
  have hκv : ∀ p, κ p = k (unplace (s x) p) := fun _ => rfl
  have hkf : EqOn (kfun κ (s x)) k (ann r) := fun z hz => by
    show k (unplace (s x) (place (s x) z)) = k z
    rw [unplace_place hs hz]
  have hsmall : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, (p.1 : ℝ) < 1 / (n + 2) → 1 - δ < ‖unplace (s x) p‖ := by
    intro δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < δ / s x from div_pos hδ hs)
    refine ⟨n, fun p hp => ?_⟩
    rw [norm_unplace]
    have h1 : (p.1 : ℝ) < δ / s x :=
      hp.trans (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn)
    rw [lt_div_iff₀ hs] at h1
    have := Real.add_one_le_exp (-s x * p.1)
    linarith
  have hsmall' : ∀ δ > 0, ∃ n : ℕ, ∀ p : Dom, 1 - 1 / (n + 2) < (p.1 : ℝ) → ‖unplace (s x) p‖ < r + δ := by
    intro δ hδ
    have hc : Tendsto (fun t : ℝ => Real.exp (-s x * (1 - t))) (𝓝 0) (𝓝 r) := by
      have : Continuous fun t : ℝ => Real.exp (-s x * (1 - t)) := by fun_prop
      have h := this.tendsto 0
      rwa [sub_zero, mul_one] at h
    obtain ⟨d, hd, hdb⟩ := Metric.tendsto_nhds_nhds.1 hc δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
    refine ⟨n, fun p hp => ?_⟩
    have h2 : (1 : ℝ) / (n + 2) < d :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
    have h3 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have := hdb (x := 1 / (n + 2)) (by rwa [Real.dist_eq, sub_zero, abs_of_pos h3])
    rw [Real.dist_eq] at this
    have h4 := (abs_lt.1 this).2
    rw [norm_unplace]
    have : Real.exp (-s x * p.1) ≤ Real.exp (-s x * (1 - 1 / (n + 2))) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hp.le hs.le
      linarith
    linarith
  have hnear : ∀ p : Dom, ∀ e : ℂ, ‖unplace (s x) p - e‖ ≤ 1 - ‖unplace (s x) p‖ + ‖(p.2 : ℂ) - e‖ := by
    intro p e
    have h1 : ‖unplace (s x) p - (p.2 : ℂ)‖ = 1 - ‖unplace (s x) p‖ := by
      have h2 : ‖unplace (s x) p‖ < 1 := (hunA p).2
      have : unplace (s x) p - (p.2 : ℂ) = ((‖unplace (s x) p‖ - 1 : ℝ) : ℂ) * (p.2 : ℂ) := by
        rw [norm_unplace, unplace]
        push_cast
        ring
      rw [this, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      ring
    have := norm_sub_le_norm_sub_add_norm_sub (unplace (s x) p) (p.2 : ℂ) e
    linarith
  have hfk : ∀ p, f (ret (κ p)) = m (pt (unplace (s x) p)) := by
    intro p
    have h1 : ‖κ p‖ < 1 := by
      rw [hκv]
      exact mem_ball_zero_iff.1 (hkb _ (hunA p))
    rw [hfv, ret_of_mem h1.le, hκv, hDk _ (hunA p)]
  have hann : AnnGood c s x f κ := by
    refine ⟨hs, fun z hz h => hedge z hz (hfill (hstub h)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hkd.congr hkf
    · intro p q h
      have := hki (hunA p) (hunA q) h
      rw [← (unplace_spec hs p).2, ← (unplace_spec hs q).2, this]
    · intro p
      refine ⟨?_, fun h => ?_⟩
      · rw [hκv]
        exact mem_ball_zero_iff.1 (hkb _ (hunA p))
      · rw [hfk] at h
        exact (hmR _ (hunA p)).2 (hstub h)
    · intro n
      obtain ⟨δ, hδ, h⟩ := hout (1 / (n + 1)) (by positivity)
      obtain ⟨j, hj⟩ := hsmall δ hδ
      exact ⟨j, fun p _ hp => (h _ (hunA p) (hj p hp)).le⟩
    · intro n
      -- near `K` the chart is near the third curve
      have hT : ∃ η > 0, ∀ z ∈ ball (0 : ℂ) 1 \ K, ∀ q ∈ K, ‖z - q‖ < η →
          infDist (D (pt z)) (c x).trace ≤ 1 / (n + 1) := by
        set T : Set Ball := {w | (w : ℂ) ∈ closure (ball (0 : ℂ) 1 \ K) ∧ 1 / (n + 1) ≤ infDist (f w) (c x).trace}
          with hTd
        have hTc : IsCompact T := by
          refine IsClosed.isCompact (IsClosed.inter (isClosed_closure.preimage continuous_subtype_val) ?_)
          exact isClosed_le continuous_const ((continuous_infDist_pt _).comp f.continuous)
        have hTK : ∀ w ∈ T, (w : ℂ) ∉ K := by
          rintro w ⟨hwcl, hwd⟩ hwK
          have hwb : (w : ℂ) ∈ ball (0 : ℂ) 1 := hwK.1
          have hfw : f w = pt (g w) := by rw [hfv, hptg _ hwb]
          have hns : f w ∉ (c x).trace := fun h => by
            rw [infDist_zero_of_mem h] at hwd
            exact absurd hwd (not_le.2 (by positivity))
          have h1 : (pt ⁻¹' (c x).traceᶜ) ∈ 𝓝 (g w) := by
            refine continuous_pt.continuousAt.preimage_mem_nhds ?_
            exact (trace_compact (c x)).1.isClosed.isOpen_compl.mem_nhds (hfw ▸ hns)
          obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.1 h1
          have h2 : ∀ᶠ z in 𝓝 (w : ℂ), g z ∈ ball (g w) d ∧ z ∈ ball (0 : ℂ) 1 := by
            refine Eventually.and ?_ (isOpen_ball.mem_nhds hwb)
            exact (hgd.differentiableAt (isOpen_ball.mem_nhds hwb)).continuousAt.eventually (ball_mem_nhds _ hd)
          obtain ⟨z, hzA, hz2, hz3⟩ := ((mem_closure_iff_frequently.1 hwcl).and_eventually h2).exists
          have hzU : D (pt z) ∈ U := by
            by_contra h
            exact hzA.2 ⟨hz3, h⟩
          have hball : IsPreconnected (pt '' ball (g w) d) :=
            (convex_ball (g w) d).isPreconnected.image _ continuous_pt.continuousOn
          have hsub : pt '' ball (g w) d ⊆ (c x).traceᶜ := by
            rintro _ ⟨v, hv, rfl⟩
            exact hdb hv
          have hzm : D (pt z) ∈ pt '' ball (g w) d := ⟨g z, hz2, hptg z hz3⟩
          have h3 := hball.subset_connectedComponentIn hzm hsub
          rw [← connectedComponentIn_eq hzU] at h3
          have : f w ∈ U := h3 ⟨g w, mem_ball_self hd, hfw.symm⟩
          rw [hfv] at this
          exact hwK.2 this
        rcases T.eq_empty_or_nonempty with he | hne
        · refine ⟨1, one_pos, fun z hz q _ _ => ?_⟩
          have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
          have : (⟨z, hzc⟩ : Ball) ∉ T := by rw [he]; exact notMem_empty _
          exact le_of_lt (not_le.1 fun h => this ⟨subset_closure hz, h⟩)
        have hTv : IsCompact (Subtype.val '' T) := hTc.image continuous_subtype_val
        obtain ⟨η, hη, hηd⟩ : ∃ η > 0, ∀ v ∈ Subtype.val '' T, ∀ q ∈ K, η ≤ ‖v - q‖ := by
          have hpos : ∀ v ∈ Subtype.val '' T, 0 < infDist v K := by
            rintro _ ⟨w, hw, rfl⟩
            exact (hKc.isClosed.notMem_iff_infDist_pos hKne).1 (hTK w hw)
          obtain ⟨v0, hv0, hmin⟩ := hTv.exists_isMinOn (hne.image _) (continuous_infDist_pt K).continuousOn
          refine ⟨_, hpos v0 hv0, fun v hv q hq => ?_⟩
          rw [← dist_eq_norm]
          exact (show infDist v0 K ≤ infDist v K from hmin hv).trans (infDist_le_dist_of_mem hq)
        refine ⟨η, hη, fun z hz q hq hzq => ?_⟩
        have hzc : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz.1
        refine le_of_lt (not_le.1 fun h => ?_)
        have hzT : (⟨z, hzc⟩ : Ball) ∈ T := ⟨subset_closure hz, h⟩
        exact absurd hzq (not_lt.2 (hηd z ⟨_, hzT, rfl⟩ q hq))
      obtain ⟨η, hη, hηd⟩ := hT
      obtain ⟨δ, hδ, h⟩ := hin η hη
      obtain ⟨j, hj⟩ := hsmall' δ hδ
      refine ⟨j, fun p _ hp => ?_⟩
      obtain ⟨q, hq, hqd⟩ := h _ (hunA p) (hj p hp)
      have h1 := hηd (k (unplace (s x) p)) (hkim ▸ mem_image_of_mem k (hunA p)) q hq hqd
      rw [hDk _ (hunA p)] at h1
      rwa [hfk]
    · intro n
      have h1 := Metric.tendsto_nhdsWithin_nhds.1 hk1 (1 / (n + 1)) (by positivity)
      obtain ⟨δ, hδ, h⟩ := h1
      obtain ⟨j1, hj1⟩ := hsmall (δ / 2) (half_pos hδ)
      obtain ⟨j2, hj2⟩ := exists_nat_one_div_lt (half_pos hδ)
      refine ⟨max j1 j2, fun p _ hp1 hp2 => ?_⟩
      have hle : ∀ j ≤ max j1 j2, (1 : ℝ) / ((max j1 j2 : ℕ) + 2) ≤ 1 / (j + 2) := fun j hj =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 2)
      have h2 := hj1 p (hp1.trans_le (hle _ (le_max_left _ _)))
      have h3 : ‖(p.2 : ℂ) - 1‖ < δ / 2 :=
        (hp2.trans_le (hle _ (le_max_right _ _))).trans
          (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hj2)
      have h4 := hnear p 1
      have h5 : dist (unplace (s x) p) 1 < δ := by
        rw [dist_eq_norm]
        linarith
      have := h (hunA p) h5
      rw [dist_eq_norm] at this
      exact this.le
    · intro j
      by_contra hcon
      push Not at hcon
      choose p _ hp1 hp2 hp3 using fun n : ℕ => hcon n n
      obtain ⟨e, -, φ, hφ, he⟩ := isCompact_univ.tendsto_subseq (x := fun n => ((p n).2 : Circle))
        fun _ => mem_univ _
      have hec : Tendsto (fun n => (((p (φ n)).2 : Circle) : ℂ)) atTop (𝓝 (e : ℂ)) :=
        (continuous_subtype_val.tendsto e).comp he
      have hen : ‖(e : ℂ)‖ = 1 := Circle.norm_coe e
      have he1 : 1 / ((j : ℝ) + 2) ≤ ‖(e : ℂ) - 1‖ :=
        ge_of_tendsto' (hec.sub_const 1).norm fun n => (hp2 (φ n)).le
      have hne1 : (e : ℂ) ≠ 1 := fun h => by
        rw [h, sub_self, norm_zero] at he1
        exact absurd he1 (not_le.2 (by positivity))
      -- the height of `e` on the right edge
      set y := toIocMod Real.two_pi_pos 0 (e : ℂ).arg with hy
      have hye : Complex.exp (y * Complex.I) = e := by
        have h1 : Circle.exp y = e := by
          have : Circle.exp y = Circle.exp (e : ℂ).arg := by
            rw [Circle.exp_eq_exp]
            refine ⟨-toIocDiv Real.two_pi_pos 0 (e : ℂ).arg, ?_⟩
            rw [hy, toIocMod, zsmul_eq_mul]
            push_cast
            ring
          rw [this, Circle.exp_arg]
        rw [← Circle.coe_exp, h1]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h1 := toIocMod_mem_Ioc Real.two_pi_pos 0 (e : ℂ).arg
        rw [zero_add, ← hy] at h1
        refine ⟨h1.1, lt_of_le_of_ne h1.2 fun h => hne1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', ha', hta⟩ := hfits y hyI
      have h1 := hlim y (cis a') hta
      rw [hye] at h1
      have hsn : Tendsto (fun n : ℕ => unplace (s x) (p (φ n))) atTop (𝓝[ann r] (e : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hunA _⟩
        have hu0 : Tendsto (fun n : ℕ => ((p (φ n)).1 : ℝ)) atTop (𝓝 0) :=
          squeeze_zero (fun n => (p (φ n)).1.2.1.le) (fun n => (hp1 (φ n)).le)
            (((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).comp
              hφ.tendsto_atTop |>.congr fun n => by simp only [Function.comp]; push_cast; ring_nf)
        have hr' : Tendsto (fun n : ℕ => ((Real.exp (-s x * (p (φ n)).1) : ℝ) : ℂ)) atTop (𝓝 1) := by
          have := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto (-s x * 0)).comp
            (hu0.const_mul (-s x))
          rw [mul_zero, Function.comp_apply, Real.exp_zero, Complex.ofReal_one] at this
          exact this
        have := hr'.mul hec
        rwa [one_mul] at this
      have h2 : Tendsto (fun n => κ (p (φ n))) atTop (𝓝 1) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
          (fun n => (hp3 (φ n)).le) ?_)
        exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).congr fun n => rfl
      have h3 : cis a' = 1 := tendsto_nhds_unique (h1.comp hsn) h2
      have h4 : Circle.exp a' = 1 := Circle.ext (by rw [Circle.coe_exp]; exact h3)
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h4
      have h5 : (0 : ℝ) < n := by
        have := ha'.1
        rw [hn] at this
        exact pos_of_mul_pos_left this Real.two_pi_pos.le
      have h6 : (n : ℝ) < 1 := by
        have := ha'.2
        rw [hn] at this
        exact lt_of_mul_lt_mul_right (by rwa [one_mul]) Real.two_pi_pos.le
      have h7 : (0 : ℤ) < n := by exact_mod_cast h5
      have h8 : n < (1 : ℤ) := by exact_mod_cast h6
      omega
  have hclA : closure (ann r) ⊆ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hAb : ann r ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.2.le
  have hAc : IsCompact (closure (ann r)) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_minimal hAb isClosed_closedBall)
  have hext : ∀ z0 ∈ closure (ann r), ∃ v : ℂ, Tendsto k (𝓝[ann r] z0) (𝓝 v) := by
    intro z0 hz0
    have hz0' := hclA hz0
    have hne : (𝓝[ann r] z0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz0
    by_cases hA : z0 ∈ ann r
    · exact ⟨k z0, ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hA)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds⟩
    rcases hz0'.2.eq_or_lt with h1 | h1
    · -- the outer circle
      by_cases hz1 : z0 = 1
      · exact ⟨1, hz1 ▸ hk1⟩
      set y := toIocMod Real.two_pi_pos 0 z0.arg with hy
      have hye : Complex.exp (y * Complex.I) = z0 := by
        have h2 : Complex.exp (z0.arg * Complex.I) = z0 := by
          have := Complex.norm_mul_exp_arg_mul_I z0
          rwa [h1, Complex.ofReal_one, one_mul] at this
        have h3 : (y : ℂ) * Complex.I
            = z0.arg * Complex.I - (toIocDiv Real.two_pi_pos 0 z0.arg : ℤ) * (2 * π * Complex.I) := by
          rw [hy, toIocMod, zsmul_eq_mul]
          push_cast
          ring
        rw [h3, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, h2]
      have hyI : y ∈ Ioo 0 (2 * π) := by
        have h2 := toIocMod_mem_Ioc Real.two_pi_pos 0 z0.arg
        rw [zero_add, ← hy] at h2
        refine ⟨h2.1, lt_of_le_of_ne h2.2 fun h => hz1 ?_⟩
        rw [← hye, h]
        push_cast
        exact Complex.exp_two_pi_mul_I
      obtain ⟨a', -, hta⟩ := hfits y hyI
      have h2 := hlim y (cis a') hta
      rw [hye] at h2
      exact ⟨_, h2⟩
    · -- the inner circle
      have hr0' : ‖z0‖ = r := by
        refine le_antisymm (not_lt.1 fun h => hA ⟨h, h1⟩) hz0'.1
      set v0 : Sph := m (pt z0) with hv0
      have hmz : Tendsto (fun z => m (pt z)) (𝓝[ann r] z0) (𝓝 v0) := by
        have h2 : pt z0 ∈ closure (pt '' ann r) :=
          image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt hz0)
        exact (hmcl _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨(continuous_pt.tendsto z0).mono_left nhdsWithin_le_nhds,
            mem_of_superset self_mem_nhdsWithin fun z hz => subset_closure (mem_image_of_mem pt hz)⟩)
      have hinK : ∀ v : ℂ, MapClusterPt v (𝓝[ann r] z0) k → v ∈ K ∧ D (pt v) = v0 := by
        intro v hv
        have hvK : v ∈ K := by
          rw [← hKc.isClosed.closure_eq, Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := hin (ε / 2) (half_pos hε)
          have he : ∀ᶠ z in 𝓝[ann r] z0, z ∈ ann r ∧ ‖z‖ < r + δ :=
            Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
              ((isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖z0‖ < r + δ by rw [hr0']; linarith)))
          have hf : ∃ᶠ z in 𝓝[ann r] z0, k z ∈ ball v (ε / 2) := hv.frequently (ball_mem_nhds v (half_pos hε))
          obtain ⟨z, hz1, hz2⟩ := (hf.and_eventually he).exists
          obtain ⟨p, hp, hpd⟩ := h z hz2.1 hz2.2
          refine ⟨p, hp, ?_⟩
          rw [mem_ball] at hz1
          rw [← dist_eq_norm] at hpd
          have := dist_triangle_left v p (k z)
          linarith
        have hvb : v ∈ ball (0 : ℂ) 1 := hvK.1
        refine ⟨hvK, ?_⟩
        have hc : ContinuousAt (fun w => D (pt w)) v := by
          have h2 : ContinuousOn (fun w => D (pt w)) (ball 0 1) :=
            hDc.comp continuous_pt.continuousOn (fun w hw => hmemD w hw)
          exact h2.continuousAt (isOpen_ball.mem_nhds hvb)
        have h3 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => D (pt (k z))) := by
          have h := MapClusterPt.continuousAt_comp (f := fun w => D (pt w)) hc hv
          exact h
        have h4 : MapClusterPt (D (pt v)) (𝓝[ann r] z0) (fun z => m (pt z)) := by
          refine ClusterPt.mono h3 (le_of_eq (Filter.map_congr ?_))
          exact mem_of_superset self_mem_nhdsWithin fun z hz => hDk z hz
        exact eq_of_nhds_neBot (ClusterPt.mono h4 hmz)
      have hmem : ∀ᶠ z in 𝓝[ann r] z0, k z ∈ closedBall (0 : ℂ) 1 :=
        mem_of_superset self_mem_nhdsWithin fun z hz => ball_subset_closedBall (hkb z hz)
      obtain ⟨v, -, hv⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt_of_frequently hmem.frequently
      refine ⟨v, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hmem fun w _ hw => ?_⟩
      obtain ⟨hv1, hv2⟩ := hinK v hv
      obtain ⟨hw1, hw2⟩ := hinK w hw
      have h5 : D (pt w) = D (pt v) := by rw [hv2, hw2]
      exact OnePoint.coe_injective (hbij.injOn (hmemD w hw1.1) (hmemD v hv1.1) h5)
  have huc : UniformContinuousOn k (ann r) := by
    have h1 : ContinuousOn (extendFrom (ann r) k) (closure (ann r)) :=
      continuousOn_extendFrom Subset.rfl hext
    refine (hAc.uniformContinuousOn_of_continuous h1).mono subset_closure |>.congr fun z hz => ?_
    exact extendFrom_eq (subset_closure hz)
      ((hkd.differentiableAt ((isOpen_ann r).mem_nhds hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨f, κ, ⟨hp, hdisk, hann⟩, hfv, fun z hz => ?_, huc.congr hkf.symm⟩
  rw [hkf hz, hfc' _ (mem_ball_zero_iff.1 (hkb z hz)).le, hDk z hz]

end

theorem exists_chart {X : Type*} (a b : X → Curve) (x : X) (D : SphereMap)
    (hp : pole ∈ cut a b x) (hD0 : D (pt 0) = pt 0) (hD : Extended D disc (region a b x))
    (hre : 0 < (deriv (localCoord D) 0).re) (him0 : (deriv (localCoord D) 0).im = 0) :
    ∃ f : Maps, DiskGood a b x f ∧ ∀ w : Ball, f w = D (pt (w : ℂ)) := by
  have hDisc : disc = pt '' ball (0 : ℂ) 1 := by
    unfold disc
    congr 1
  have hpr : pole ∉ region a b x := fun h => (connectedComponentIn_subset _ _ h) hp
  have hfinite : ∀ q ∈ region a b x, pt (value q) = q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact (hpr hq).elim
    | coe w => rfl
  obtain ⟨⟨-, hRreg, hbij, hDc, hDd⟩, hDcl⟩ := hD
  -- the chart in the finite coordinate
  set g : ℂ → ℂ := localCoord D with hg
  set R : Set ℂ := pt ⁻¹' region a b x with hR
  have hmemD : ∀ z ∈ ball (0 : ℂ) 1, pt z ∈ disc := fun z hz => hDisc ▸ mem_image_of_mem pt hz
  have hDR : ∀ z ∈ ball (0 : ℂ) 1, D (pt z) ∈ region a b x := fun z hz => hbij.mapsTo (hmemD z hz)
  have hptg : ∀ z ∈ ball (0 : ℂ) 1, pt (g z) = D (pt z) := fun z hz => hfinite _ (hDR z hz)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (hDd z (hmemD z hz) fun h => hpr (h ▸ hDR z hz)).differentiableWithinAt
  have hgi : InjOn g (ball 0 1) := by
    intro z hz w hw h
    have : D (pt z) = D (pt w) := by rw [← hptg z hz, ← hptg w hw, h]
    exact OnePoint.coe_injective (hbij.injOn (hmemD z hz) (hmemD w hw) this)
  have hgim : g '' ball 0 1 = R := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      show pt (g z) ∈ region a b x
      rw [hptg z hz]
      exact hDR z hz
    · intro hw
      obtain ⟨q, hq, hqw⟩ := hbij.surjOn hw
      rw [hDisc] at hq
      obtain ⟨z, hz, rfl⟩ := hq
      refine ⟨z, hz, ?_⟩
      show value (D (pt z)) = w
      rw [hqw]
      rfl
  -- the closed disc map
  have hclos : ∀ w : Ball, pt (w : ℂ) ∈ closure disc := by
    intro w
    have : (w : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]
      exact w.2
    rw [hDisc]
    exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt this)
  set f : Maps := ⟨fun w => D (pt (w : ℂ)),
    hDcl.comp_continuous (continuous_pt.comp continuous_subtype_val) hclos⟩ with hf
  have hfv : ∀ w : Ball, f w = D (pt (w : ℂ)) := fun _ => rfl
  have hfc' : ∀ z : ℂ, ‖z‖ ≤ 1 → f (clamp z) = D (pt z) := fun z hz => by
    rw [hfv, clamp_of_mem (mem_closedBall_zero_iff.2 hz)]
  have hfval : ∀ z ∈ ball (0 : ℂ) 1, fval f z = g z := by
    intro z hz
    unfold fval
    rw [hfc' z (mem_ball_zero_iff.1 hz).le]
    rfl
  have hedge : ∀ z : Ball, ‖(z : ℂ)‖ = 1 → f z ∉ region a b x := by
    intro z hz hzr
    have hzR : value (f z) ∈ R := by
      show pt (value (f z)) ∈ region a b x
      rw [hfinite _ hzr]
      exact hzr
    rw [← hgim] at hzR
    obtain ⟨w, hw, hwz⟩ := hzR
    have hfw : f z = D (pt w) := by rw [← hfinite _ hzr, ← hwz, hptg w hw]
    -- points near `z` are sent near `f z`, so by points near `w`
    obtain ⟨d, hd, hdb⟩ : ∃ d > 0, ball w d ⊆ ball (0 : ℂ) 1 ∧ (z : ℂ) ∉ closedBall w d := by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      refine ⟨(1 - ‖w‖) / 2, by linarith, fun v hv => ?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm] at hv
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' v w
        linarith
      · rw [mem_closedBall, dist_eq_norm] at h
        have := norm_le_norm_add_norm_sub' (z : ℂ) w
        linarith
    have ho : IsOpen (g '' ball w d) := isOpen_image_of_injOn isOpen_ball hgd hgi isOpen_ball hdb.1
    have hopen : IsOpen (pt '' (g '' ball w d)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
    have hmemz : f z ∈ pt '' (g '' ball w d) := by
      refine ⟨g w, mem_image_of_mem g (mem_ball_self hd), ?_⟩
      rw [hptg w hw, hfw]
    have hev : ∀ᶠ v : Ball in 𝓝 z, f v ∈ pt '' (g '' ball w d) ∧ (v : ℂ) ∉ closedBall w d :=
      (f.continuous.continuousAt.eventually (hopen.mem_nhds hmemz)).and
        (continuous_subtype_val.continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hdb.2))
    obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 hev
    set t := min (e / 2) (1 / 2) with ht
    have ht0 : 0 < t := lt_min (half_pos he) (by norm_num)
    have ht1 : t ≤ e / 2 := min_le_left _ _
    have ht2 : t ≤ 1 / 2 := min_le_right _ _
    set v : ℂ := ((1 - t : ℝ) : ℂ) * z with hv
    have hvn : ‖v‖ = 1 - t := by
      rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz, mul_one]
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hvn]
      linarith
    have hvd : dist (⟨v, ball_subset_closedBall hvb⟩ : Ball) z < e := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have : v - z = -((t : ℂ) * z) := by rw [hv]; push_cast; ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, hz, mul_one]
      linarith
    obtain ⟨⟨q, ⟨u, hu, huq⟩, hqv⟩, hvw⟩ := heb hvd
    have h1 : D (pt u) = D (pt v) := by
      rw [← hptg u (hdb.1 hu), huq, hqv]
      rfl
    have h2 : u = v := OnePoint.coe_injective (hbij.injOn (hmemD u (hdb.1 hu)) (hmemD v hvb) h1)
    exact hvw (ball_subset_closedBall (h2 ▸ hu))
  have hdisk : DiskGood a b x f := by
    refine ⟨?_, ?_, hedge, ?_, ?_, ?_⟩
    · rw [hfc' 0 (by simp), hD0]
    · intro z hz
      exact connectedComponentIn_subset _ _ (hDR z (mem_ball_zero_iff.2 hz))
    · intro z w hz hw h
      have := hbij.injOn (hmemD z (mem_ball_zero_iff.2 hz)) (hmemD w (mem_ball_zero_iff.2 hw)) h
      exact Subtype.ext (OnePoint.coe_injective this)
    · intro i hi n
      obtain ⟨l, hl⟩ := exists_poly_approx hgd (isCompact_closedBall (centre i) (i.2 : ℝ)) hi
        (ε := 1 / (n + 1)) (by positivity)
      refine ⟨l, fun z _ => ?_⟩
      rw [hfval _ (hi z.2)]
      exact hl _ z.2
    · refine ⟨deriv g 0, ?_, hre, him0⟩
      have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hg0 : g 0 = 0 := by
        show value (D (pt 0)) = 0
        rw [hD0]
        rfl
      have hDa : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
      have h2 : ∀ n : ℕ, ((n : ℂ) + 2) ≠ 0 := fun n => by
        have : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        exact_mod_cast this
      have hmem : ∀ n : ℕ, (1 / ((n : ℂ) + 2)) ∈ ball (0 : ℂ) 1 := by
        intro n
        rw [mem_ball_zero_iff, norm_div, norm_one]
        have : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
          have h : (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
          rw [h, Complex.norm_natCast]
          push_cast
          ring
        rw [this, div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have ht : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 2)) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => one_div_ne_zero (h2 n)⟩
        refine ((tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
        push_cast
        ring_nf
      refine (hDa.tendsto_slope.comp ht).congr fun n => ?_
      have := h2 n
      rw [hfval _ (hmem n)]
      simp only [Function.comp, slope_def_field, hg0, sub_zero]
      field_simp
  exact ⟨f, hdisk, hfv⟩

end IGBlueprint.Piece.GAMarked

end GA_Marked

section GA_Uniq
set_option autoImplicit false
attribute [-instance] IGBlueprint.curveTopology
open IGBlueprint.Lib
namespace IGBlueprint.Piece.GAUniq
open Set Metric Filter Complex IGBlueprint.Lib.N79_1Ring
open scoped Topology
noncomputable section

structure RingGood (K : Set ℂ) (r : ℝ) (k : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ k (ann r)
  inj : InjOn k (ann r)
  maps : MapsTo k (ann r) (ball 0 1 \ K)
  outer : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, 1 - δ < ‖z‖ → 1 - ε < ‖k z‖
  inner : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, ‖z‖ < r + δ → ∃ p ∈ K, ‖k z - p‖ < ε
  base : Tendsto k (𝓝[ann r] 1) (𝓝 1)

variable {r : ℝ}

/-- The closed ring of width `δ` from both edges. -/
def mid (r δ : ℝ) : Set ℂ := {z | r + δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - δ}

theorem isCompact_mid (r δ : ℝ) (hδ : 0 < δ) : IsCompact (mid r δ) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  linarith [hz.2]

theorem mid_subset {δ : ℝ} (hδ : 0 < δ) : mid r δ ⊆ ann r := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- A compact part of the ring stays away from both edges. -/
theorem subset_mid (hr : r < 1) {C : Set ℂ} (hC : IsCompact C) (h : C ⊆ ann r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ C ⊆ mid r δ := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨δ₀, hδ₀, le_rfl, empty_subset _⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn hne continuous_norm.continuousOn
  obtain ⟨b, hb, hmax⟩ := hC.exists_isMaxOn hne continuous_norm.continuousOn
  refine ⟨min δ₀ (min (‖a‖ - r) (1 - ‖b‖)),
    lt_min hδ₀ (lt_min (sub_pos.2 (h ha).1) (sub_pos.2 (h hb).2)), min_le_left _ _, fun z hz => ?_⟩
  have h1 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ ‖a‖ - r := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min δ₀ (min (‖a‖ - r) (1 - ‖b‖)) ≤ 1 - ‖b‖ := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖a‖ ≤ ‖z‖ := hmin hz
  have h4 : ‖z‖ ≤ ‖b‖ := hmax hz
  exact ⟨by linarith, by linarith⟩

/-- A connected part of the ring that misses the middle lies near one edge. -/
theorem side {r δ : ℝ} (hrδ : r + δ ≤ 1 - δ) {S : Set ℂ} (hS : IsPreconnected S) (h : ∀ z ∈ S, z ∉ mid r δ) :
    (∀ z ∈ S, ‖z‖ < r + δ) ∨ ∀ z ∈ S, 1 - δ < ‖z‖ := by
  have hd : Disjoint {z : ℂ | ‖z‖ < r + δ} {z : ℂ | 1 - δ < ‖z‖} :=
    disjoint_left.2 fun z h1 h2 => by
      have : ‖z‖ < r + δ := h1
      have : 1 - δ < ‖z‖ := h2
      linarith
  have hcov : S ⊆ {z : ℂ | ‖z‖ < r + δ} ∪ {z : ℂ | 1 - δ < ‖z‖} := fun z hz => by
    rcases lt_or_ge ‖z‖ (r + δ) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (not_le.1 fun h2 => h z hz ⟨h1, h2⟩)
  exact hS.subset_or_subset (isOpen_lt continuous_norm continuous_const)
    (isOpen_lt continuous_const continuous_norm) hd hcov

/-- Points of the ring arbitrarily close to 1. -/
theorem neBot_one (hr : r < 1) : (𝓝[ann r] (1 : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set t := min (ε / 2) (min ((1 - r) / 2) (1 / 2)) with ht
  have h0 : 0 < t := lt_min (half_pos hε) (lt_min (by linarith) (by norm_num))
  have h1 : t ≤ ε / 2 := min_le_left _ _
  have h2 : t ≤ (1 - r) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2' : t ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : ‖((1 - t : ℝ) : ℂ)‖ = |1 - t| := by rw [norm_real, Real.norm_eq_abs]
  refine ⟨((1 - t : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
  · rw [h3]
    exact lt_of_lt_of_le (show r < 1 - t by linarith) (le_abs_self _)
  · rw [h3, abs_lt]
    constructor <;> linarith
  · have : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by push_cast; ring
    rw [dist_eq_norm, this, Complex.norm_real, Real.norm_of_nonneg h0.le]
    linarith

variable {K : Set ℂ} {k k' : ℂ → ℂ} {ρ : ℝ}

/-- The image of the ring is closed in the disc without `K` and contains the outer collar. -/
theorem image_spec (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr : r < 1)
    (h : RingGood K r k) :
    closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r ∧ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} ⊆ k '' ann r := by
  have hcl : closure (k '' ann r) ∩ (ball 0 1 \ K) ⊆ k '' ann r := by
    rintro ζ ⟨hζ, hζ1, hζK⟩
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 hζ
    choose z hz hzw using hw
    have hzb : ∀ n, z n ∈ closedBall (0 : ℂ) 1 := fun n => mem_closedBall_zero_iff.2 (hz n).2.le
    obtain ⟨z0, -, φ, hφ, hzlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hzb
    have hkz : Tendsto (fun n => k (z (φ n))) atTop (𝓝 ζ) := by
      simp only [hzw]
      exact hlim.comp hφ.tendsto_atTop
    have hn : Tendsto (fun n => ‖z (φ n)‖) atTop (𝓝 ‖z0‖) := hzlim.norm
    have h1 : r ≤ ‖z0‖ := ge_of_tendsto' hn fun n => (hz (φ n)).1.le
    have h2 : ‖z0‖ ≤ 1 := le_of_tendsto' hn fun n => (hz (φ n)).2.le
    rw [mem_ball_zero_iff] at hζ1
    rcases h2.lt_or_eq with h2 | h2
    · rcases h1.lt_or_eq with h1 | h1
      · have hz0 : z0 ∈ ann r := ⟨h1, h2⟩
        have hc : Tendsto (fun n => k (z (φ n))) atTop (𝓝 (k z0)) :=
          ((h.holo.differentiableAt ((isOpen_ann r).mem_nhds hz0)).continuousAt.tendsto).comp hzlim
        exact ⟨z0, hz0, tendsto_nhds_unique hc hkz⟩
      · refine absurd ?_ hζK
        rw [← hK.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨δ, hδ, hin⟩ := h.inner (ε / 2) (half_pos hε)
        have he1 : ∀ᶠ n in atTop, ‖z (φ n)‖ < r + δ := hn.eventually (gt_mem_nhds (by linarith))
        have he2 : ∀ᶠ n in atTop, k (z (φ n)) ∈ ball ζ (ε / 2) := hkz.eventually (ball_mem_nhds _ (half_pos hε))
        obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
        obtain ⟨p, hp, hpd⟩ := hin _ (hz (φ n)) hn1
        rw [mem_ball] at hn2
        rw [← dist_eq_norm] at hpd
        refine ⟨p, hp, ?_⟩
        have := dist_triangle_left ζ p (k (z (φ n)))
        linarith
    · exfalso
      obtain ⟨δ, hδ, hout⟩ := h.outer ((1 - ‖ζ‖) / 2) (by linarith)
      have he1 : ∀ᶠ n in atTop, 1 - δ < ‖z (φ n)‖ := hn.eventually (lt_mem_nhds (by linarith))
      have he2 : ∀ᶠ n in atTop, ‖k (z (φ n))‖ < 1 - (1 - ‖ζ‖) / 2 :=
        hkz.norm.eventually (gt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (he1.and he2).exists
      exact absurd (hout _ (hz (φ n)) hn1) (not_lt.2 hn2.le)
  refine ⟨hcl, ?_⟩
  set U : Set ℂ := {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} with hU
  have hUB : U ⊆ ball 0 1 \ K := fun z hz =>
    ⟨mem_ball_zero_iff.2 hz.2, fun hzK => absurd hz.1 (not_lt.2 (hKρ z hzK))⟩
  have hVo : IsOpen (k '' ann r) := isOpen_image_of_injOn (isOpen_ann r) h.holo h.inj (isOpen_ann r) Subset.rfl
  have hne : (U ∩ k '' ann r).Nonempty := by
    have := neBot_one hr
    have hUev : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), k z ∈ {z : ℂ | ρ < ‖z‖} :=
      h.base.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds (by simpa using hρ))
    obtain ⟨z, hz1, hz2⟩ := (hUev.and self_mem_nhdsWithin).exists
    exact ⟨k z, ⟨hz1, mem_ball_zero_iff.1 (h.maps hz2).1⟩, z, hz2, rfl⟩
  refine (isPreconnected_ring hρ0).subset_of_closure_inter_subset hVo hne ?_
  rintro ζ ⟨hζ, hζU⟩
  exact hcl ⟨hζ, hUB hζU⟩

/-- Two such maps have the same image. -/
theorem image_eq (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 ≤ r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k') : k '' ann r ⊆ k' '' ann r := by
  have s := image_spec hK hρ hρ0 hKρ hr h
  have s' := image_spec hK hρ hρ0 hKρ hr h'
  have hVo' : IsOpen (k' '' ann r) :=
    isOpen_image_of_injOn (isOpen_ann r) h'.holo h'.inj (isOpen_ann r) Subset.rfl
  have hV : IsPreconnected (k '' ann r) :=
    (isPreconnected_ring hr0).image k h.holo.continuousOn
  have hne : (k '' ann r ∩ k' '' ann r).Nonempty := by
    have hm : (((ρ + 1) / 2 : ℝ) : ℂ) ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < 1} := by
      have : ‖(((ρ + 1) / 2 : ℝ) : ℂ)‖ = (ρ + 1) / 2 := by
        rw [norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
    exact ⟨_, s.2 hm, s'.2 hm⟩
  refine hV.subset_of_closure_inter_subset hVo' hne ?_
  rintro ζ ⟨hζ, z, hz, rfl⟩
  exact s'.1 ⟨hζ, h.maps hz⟩

/-- The change of ring variable sends each edge to itself. -/
theorem collar (hr0 : 0 ≤ r) (hr : r < 1) (h : RingGood K r k) (h' : RingGood K r k')
    (him : k '' ann r = k' '' ann r) (hK : IsClosed K) (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ)
    {f g : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z)
    (hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z)
    (hfc : ContinuousOn f (ann r)) (hgc : ContinuousOn g (ann r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε) := by
  have hfg : ∀ z ∈ ann r, f (g z) = z := fun z hz =>
    h'.inj (hf _ (hg z hz).1).1 hz (by rw [(hf _ (hg z hz).1).2, (hg z hz).2])
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  set e := min ε ((1 - r) / 4) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have her : e ≤ (1 - r) / 4 := min_le_right _ _
  have hgm : IsCompact (g '' mid r e) := (isCompact_mid r e he0).image_of_continuousOn (hgc.mono (mid_subset he0))
  obtain ⟨d, hd0, hde, hdm⟩ := subset_mid hr hgm
    (image_subset_iff.2 fun z hz => (hg z (mid_subset he0 hz)).1) he0
  have hfm : IsCompact (f '' mid r d) := (isCompact_mid r d hd0).image_of_continuousOn (hfc.mono (mid_subset hd0))
  obtain ⟨d2, hd20, hd2e, hd2m⟩ := subset_mid hr hfm
    (image_subset_iff.2 fun z hz => (hf z (mid_subset hd0 hz)).1) he0
  -- the two collars of width `d`
  set Co : Set ℂ := {z | 1 - d < ‖z‖ ∧ ‖z‖ < 1} with hCo
  set Ci : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < r + d} with hCi
  have hCoA : Co ⊆ ann r := fun z hz => ⟨by linarith [hz.1], hz.2⟩
  have hCiA : Ci ⊆ ann r := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
  have hmiss : ∀ z ∈ ann r, z ∉ mid r d → f z ∉ mid r e := fun z hz hzm hfz =>
    hzm (hdm ⟨f z, hfz, hgf z hz⟩)
  have hsCo : IsPreconnected (f '' Co) :=
    (isPreconnected_ring (by linarith)).image f (hfc.mono hCoA)
  have hsCi : IsPreconnected (f '' Ci) := (isPreconnected_ring hr0).image f (hfc.mono hCiA)
  -- near 1 the change of variable is near the outer edge
  have hbase : ∃ z ∈ Co, 1 - e < ‖f z‖ := by
    have hk'm : IsCompact (k' '' mid r e) :=
      (isCompact_mid r e he0).image_of_continuousOn (h'.holo.continuousOn.mono (mid_subset he0))
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ, ρ ≤ η ∧ η < 1 ∧ ∀ w ∈ k' '' mid r e, ‖w‖ ≤ η := by
      rcases (k' '' mid r e).eq_empty_or_nonempty with hem | hne
      · exact ⟨ρ, le_rfl, hρ, by simp [hem]⟩
      obtain ⟨w0, hw0, hmax⟩ := hk'm.exists_isMaxOn hne continuous_norm.continuousOn
      have h1 : ‖w0‖ < 1 := by
        obtain ⟨x, hx, rfl⟩ := hw0
        exact mem_ball_zero_iff.1 (h'.maps (mid_subset he0 hx)).1
      exact ⟨max ρ ‖w0‖, le_max_left _ _, max_lt hρ h1, fun w hw => (hmax hw).trans (le_max_right _ _)⟩
    set U : Set ℂ := {z : ℂ | η < ‖z‖ ∧ ‖z‖ < 1} with hU
    have hUk : U ⊆ k' '' ann r := fun w hw =>
      (image_spec hK hρ hρ0 hKρ hr h').2 ⟨lt_of_le_of_lt hη0 hw.1, hw.2⟩
    set gi := Function.invFunOn k' (ann r) with hgi
    have hgic : ContinuousOn gi U :=
      (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).continuousOn.mono hUk
    have hS : IsPreconnected (gi '' U) := (isPreconnected_ring (hρ0.trans hη0)).image gi hgic
    have hSm : ∀ x ∈ gi '' U, x ∉ mid r e := by
      rintro _ ⟨w, hw, rfl⟩ hm
      have hk : k' (gi w) = w := Function.invFunOn_eq (hUk hw)
      exact absurd hw.1 (not_lt.2 (hη.2 w ⟨gi w, hm, hk⟩))
    have := neBot_one hr
    have hnear : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - e < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    have hk'U : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k' z‖ :=
      h'.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    obtain ⟨x, ⟨hx1, hxA⟩, hx2⟩ := (hnear.and hk'U).exists
    have hxU : k' x ∈ U := ⟨hx2, mem_ball_zero_iff.1 (h'.maps hxA).1⟩
    have hxS : x ∈ gi '' U := ⟨k' x, hxU, h'.inj.leftInvOn_invFunOn hxA⟩
    have hout : ∀ x ∈ gi '' U, 1 - e < ‖x‖ := by
      rcases side (by linarith) hS hSm with hin | hout
      · exact absurd (hin x hxS) (not_lt.2 (by linarith))
      · exact hout
    have hkU : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), η < ‖k z‖ :=
      h.base.norm.eventually (lt_mem_nhds (show η < ‖(1:ℂ)‖ by rw [norm_one]; exact hη.1))
    have hnear' : ∀ᶠ z in 𝓝[ann r] (1 : ℂ), 1 - d < ‖z‖ ∧ z ∈ ann r := by
      refine Eventually.and (eventually_nhdsWithin_of_eventually_nhds ?_) self_mem_nhdsWithin
      exact continuous_norm.continuousAt.eventually (lt_mem_nhds (show _ < ‖(1:ℂ)‖ by rw [norm_one]; linarith))
    obtain ⟨z, ⟨hz1, hzA⟩, hz2⟩ := (hnear'.and hkU).exists
    refine ⟨z, ⟨hz1, hzA.2⟩, hout _ ⟨k z, ⟨hz2, mem_ball_zero_iff.1 (h.maps hzA).1⟩, ?_⟩⟩
    rw [← (hf z hzA).2]
    exact h'.inj.leftInvOn_invFunOn (hf z hzA).1
  have hCoS : ∀ x ∈ f '' Co, 1 - e < ‖x‖ := by
    rcases side (r := r) (δ := e) (by linarith) hsCo (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCoA hz) fun hm => absurd hz.1 (not_lt.2 hm.2)) with hin | hout
    · obtain ⟨z, hz, h1⟩ := hbase
      exact absurd (hin _ ⟨z, hz, rfl⟩) (not_lt.2 (by linarith))
    · exact hout
  have hCiS : ∀ x ∈ f '' Ci, ‖x‖ < r + e := by
    rcases side (r := r) (δ := e) (by linarith) hsCi (by
      rintro _ ⟨z, hz, rfl⟩
      exact hmiss z (hCiA hz) fun hm => absurd hz.2 (not_lt.2 hm.1)) with hin | hout
    · exact hin
    exfalso
    set t := r + d2 / 2 with ht
    have htn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have htA : (t : ℂ) ∈ ann r := ⟨by rw [htn]; linarith, by rw [htn]; linarith⟩
    have hft := hfg _ htA
    have hgt := (hg _ htA).1
    have htl : ‖(t : ℂ)‖ < r + d2 := by rw [htn]; linarith
    by_cases hm : g t ∈ mid r d
    · exact absurd (hd2m ⟨_, hm, hft⟩).1 (not_le.2 htl)
    rcases side (r := r) (δ := d) (by linarith) (isPreconnected_singleton (x := g t))
        (by rintro x rfl; exact hm) with h1 | h1
    · have := hout _ ⟨g t, ⟨hgt.1, h1 _ rfl⟩, hft⟩
      linarith
    · have := hCoS _ ⟨g t, ⟨h1 _ rfl, hgt.2⟩, hft⟩
      linarith
  refine ⟨d, hd0, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have := hCoS _ ⟨z, ⟨h1, hz.2⟩, rfl⟩
    linarith
  · have := hCiS _ ⟨z, ⟨hz.1, h1⟩, rfl⟩
    linarith

/-- A change of ring variable that keeps both edges does not increase the modulus. -/
theorem norm_le_of_edges (hr0 : 0 < r) {f : ℂ → ℂ} (hf : ∀ z ∈ ann r, f z ∈ ann r)
    (hd : DifferentiableOn ℂ f (ann r))
    (he : ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ann r, (1 - δ < ‖z‖ → 1 - ε < ‖f z‖) ∧ (‖z‖ < r + δ → ‖f z‖ < r + ε))
    {z : ℂ} (hz : z ∈ ann r) : ‖f z‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := he (ε * r / 2) (by positivity)
  set s := min (min (δ / 2) ((‖z‖ - r) / 2)) (min ((1 - ‖z‖) / 2) (ε * r / 2)) with hs
  have hs0 : 0 < s := lt_min (lt_min (half_pos hδ) (by linarith [hz.1])) (lt_min (by linarith [hz.2]) (by positivity))
  have h1 : s ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : s ≤ (‖z‖ - r) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : s ≤ (1 - ‖z‖) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : s ≤ ε * r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set W : Set ℂ := {w | r + s < ‖w‖ ∧ ‖w‖ < 1 - s} with hW
  have hWo : IsOpen W :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWc : closure W ⊆ mid r s := closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hWb : Bornology.IsBounded W := (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun w hw => by
    rw [mem_closedBall_zero_iff]; linarith [hw.2]
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hd.div differentiableOn_id hne
  have hdc : DiffContOnCl ℂ (fun w => f w / w) W :=
    ⟨hq.mono ((subset_closure.trans hWc).trans (mid_subset hs0)),
      hq.continuousOn.mono (hWc.trans (mid_subset hs0))⟩
  have hfr : ∀ w ∈ frontier W, ‖f w / w‖ ≤ 1 + ε := by
    intro w hw
    rw [hWo.frontier_eq] at hw
    have hwm := hWc hw.1
    have hwA := mid_subset hs0 hwm
    have hwn : r < ‖w‖ := hwA.1
    rw [norm_div, div_le_iff₀ (hr0.trans hwn)]
    have hfw := hf w hwA
    have hed : ‖w‖ = r + s ∨ ‖w‖ = 1 - s := by
      by_contra hc
      rw [not_or] at hc
      exact hw.2 ⟨lt_of_le_of_ne hwm.1 (Ne.symm hc.1), lt_of_le_of_ne hwm.2 hc.2⟩
    have hεr : ε * r ≤ ε * ‖w‖ := mul_le_mul_of_nonneg_left hwn.le hε.le
    have : (1 + ε) * ‖w‖ = ‖w‖ + ε * ‖w‖ := by ring
    rw [this]
    rcases hed with hed | hed
    · have := (h w hwA).2 (by linarith)
      linarith
    · have := hfw.2
      linarith
  have hzW : z ∈ closure W := subset_closure ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have := Complex.norm_le_of_forall_mem_frontier_norm_le hWb hdc hfr hzW
  rw [norm_div, div_le_iff₀ (hr0.trans hz.1)] at this
  have h5 : (1 + ε) * ‖z‖ = ‖z‖ + ε * ‖z‖ := by ring
  have h6 : ε * ‖z‖ ≤ ε := mul_le_of_le_one_right hε.le hz.2.le
  linarith

/-- The normalized ring map is unique. -/
theorem RingGood.unique (hK : IsClosed K) (hρ : ρ < 1) (hKρ : ∀ p ∈ K, ‖p‖ ≤ ρ) (hr0 : 0 < r) (hr : r < 1)
    (h : RingGood K r k) (h' : RingGood K r k')
    (honly : ∀ c : ℂ, ‖c‖ = 1 → c ≠ 1 → ¬Tendsto k' (𝓝[ann r] c) (𝓝 1)) : EqOn k k' (ann r) := by
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have him : k '' ann r = k' '' ann r :=
    Subset.antisymm (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h h') (image_eq hK hρ'1 hρ'0 hKρ' hr0.le hr h' h)
  set f := fun z => Function.invFunOn k' (ann r) (k z) with hfd
  set g := fun z => Function.invFunOn k (ann r) (k' z) with hgd
  have hf : ∀ z ∈ ann r, f z ∈ ann r ∧ k' (f z) = k z := fun z hz => by
    have : k z ∈ k' '' ann r := him ▸ mem_image_of_mem k hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hg : ∀ z ∈ ann r, g z ∈ ann r ∧ k (g z) = k' z := fun z hz => by
    have : k' z ∈ k '' ann r := him ▸ mem_image_of_mem k' hz
    exact ⟨Function.invFunOn_mem this, Function.invFunOn_eq this⟩
  have hfdiff : DifferentiableOn ℂ f (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h'.holo h'.inj).comp h.holo
      (fun z hz => him ▸ mem_image_of_mem k hz)
  have hgdiff : DifferentiableOn ℂ g (ann r) :=
    (differentiableOn_invFunOn (isOpen_ann r) h.holo h.inj).comp h'.holo
      (fun z hz => him.symm ▸ mem_image_of_mem k' hz)
  have hfz : ∀ z ∈ ann r, ‖f z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hf z hz).1) hfdiff
      (fun ε hε => collar hr0.le hr h h' him hK hρ'1 hρ'0 hKρ' hf hg hfdiff.continuousOn hgdiff.continuousOn hε) hz
  have hgz : ∀ z ∈ ann r, ‖g z‖ ≤ ‖z‖ := fun z hz =>
    norm_le_of_edges hr0 (fun z hz => (hg z hz).1) hgdiff
      (fun ε hε => collar hr0.le hr h' h him.symm hK hρ'1 hρ'0 hKρ' hg hf hgdiff.continuousOn hfdiff.continuousOn hε) hz
  have hgf : ∀ z ∈ ann r, g (f z) = z := fun z hz =>
    h.inj (hg _ (hf z hz).1).1 hz (by rw [(hg _ (hf z hz).1).2, (hf z hz).2])
  have heq : ∀ z ∈ ann r, ‖f z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hfz z hz) (by simpa [hgf z hz] using hgz _ (hf z hz).1)
  have hne : ∀ w ∈ ann r, w ≠ 0 := fun w hw h0 => by
    have := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hq : DifferentiableOn ℂ (fun w => f w / w) (ann r) := hfdiff.div differentiableOn_id hne
  have hq1 : ∀ w ∈ ann r, ‖f w / w‖ = 1 := fun w hw => by
    rw [norm_div, heq w hw, div_self (norm_ne_zero_iff.2 (hne w hw))]
  set z0 : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hz0
  have hz0A : z0 ∈ ann r := by
    have : ‖z0‖ = (r + 1) / 2 := by rw [hz0, norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hconst : EqOn (fun w => f w / w) (Function.const ℂ (f z0 / z0)) (ann r) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (isPreconnected_ring hr0.le) (isOpen_ann r) hq hz0A
      (fun w hw => by simp only [Function.comp, mem_setOf_eq, hq1 w hw, hq1 z0 hz0A, le_refl])
  set c := f z0 / z0 with hc
  have hc1 : ‖c‖ = 1 := hq1 z0 hz0A
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  have hfc : ∀ w ∈ ann r, f w = c * w := fun w hw => by
    have := hconst hw
    simp only [Function.const_apply] at this
    rwa [div_eq_iff (hne w hw)] at this
  have hkk : ∀ w ∈ ann r, k w = k' (c * w) := fun w hw => by rw [← hfc w hw, (hf w hw).2]
  have hc_eq : c = 1 := by
    by_contra hcne
    refine honly c hc1 hcne ?_
    have hrot : ∀ w ∈ ann r, c⁻¹ * w ∈ ann r := fun w hw => by
      have : ‖c⁻¹ * w‖ = ‖w‖ := by rw [norm_mul, norm_inv, hc1, inv_one, one_mul]
      exact ⟨by rw [this]; exact hw.1, by rw [this]; exact hw.2⟩
    have ht : Tendsto (fun w => c⁻¹ * w) (𝓝[ann r] c) (𝓝[ann r] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin hrot⟩
      have : Tendsto (fun w => c⁻¹ * w) (𝓝 c) (𝓝 (c⁻¹ * c)) := (continuous_const_mul c⁻¹).tendsto c
      rw [inv_mul_cancel₀ hc0] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (h.base.comp ht).congr' (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    show k (c⁻¹ * w) = k' w
    rw [hkk _ (hrot w hw), mul_inv_cancel_left₀ hc0]
  intro w hw
  rw [hkk w hw, hc_eq, one_mul]

end
end IGBlueprint.Piece.GAUniq

end GA_Uniq

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- The clause of `marked` with the ray, for a cut that has all the other clauses, is an analytic condition on the cut.
Used by c3 (`GrowthAnalytic` of 79.1, for the grown cut) and by s3 (`GoodBorel` of the selector). -/
def RayAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Set (AnnularCut × Y)), MeasurableSet Q ∧
    ∀ I : AnnularCut, I.outer.good → I.fill ⊆ I.outer.region → IsCompact I.fill → 0 < I.modulus →
      Extended I.map (pt '' AnnularCut.ring I.modulus) I.region → I.logPoint (I.driver*Complex.I) = I.stub.finish →
      I.force-I.driver ∈ Icc 0 fullTurn → I.fits →
      ((∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e) ↔ ∃ y, (I, y) ∈ Q)

/-- The part of `lineBefore` that does not read the field. -/
def basicLine (I : AnnularCut) (A : Curve) : Prop :=
  A.Simple ∧ A.start = I.start false ∧ A.finish ∈ I.strip ∧ A.trace ⊆ I.strip ∪ I.base

/-- PIECE: on a marked cut, "`J` is the cut grown along `A` to level `s`" is an analytic relation. -/
def GrowthAnalytic : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
    (Q : Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Y)), MeasurableSet Q ∧
    ∀ (I J : AnnularCut) (s : ℝ) (A : Curve), I.marked → basicLine I A →
      (I.growthCut A s J ↔ ∃ y, ((((I, s), A), J), y) ∈ Q)

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Standard Borel structure of the cuts -/

set_option synthInstance.maxSize 1000 in
theorem outer_standard : StandardBorelSpace OuterObservation :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace OuterObservation := outer_standard

set_option synthInstance.maxSize 1000 in
theorem cut_standard : StandardBorelSpace AnnularCut :=
  IGBlueprint.Lib.N79_1Std.standard_of_observed
    (fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force))
    (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩) (fun _ => rfl) (fun _ => rfl)

instance : StandardBorelSpace AnnularCut := cut_standard

theorem measurable_cut :
    Measurable (fun J : AnnularCut => (J.outer, J.stub, J.time, J.modulus, J.driver, J.force)) :=
  comap_measurable _

theorem measurable_outer_data : Measurable
    (fun M : OuterObservation => (M.paths, M.receiverEnds, M.jumps, M.offsets, M.seeds, M.spots)) :=
  comap_measurable _

def ga (x : AnnularCut) : Curve := x.outer.paths.1
def gb (x : AnnularCut) : Curve := x.outer.paths.2
def gc (x : AnnularCut) : Curve := x.stub
def gs (x : AnnularCut) : ℝ := x.modulus

theorem measurable_outer : Measurable (fun J : AnnularCut => J.outer) := measurable_cut.fst
theorem measurable_gc : Measurable gc := measurable_cut.snd.fst
theorem measurable_time : Measurable (fun J : AnnularCut => J.time) := measurable_cut.snd.snd.fst
theorem measurable_gs : Measurable gs := measurable_cut.snd.snd.snd.fst
theorem measurable_driver : Measurable (fun J : AnnularCut => J.driver) := measurable_cut.snd.snd.snd.snd.fst
theorem measurable_force : Measurable (fun J : AnnularCut => J.force) := measurable_cut.snd.snd.snd.snd.snd
theorem measurable_ga : Measurable ga := (measurable_outer_data.fst.comp measurable_outer).fst
theorem measurable_gb : Measurable gb := (measurable_outer_data.fst.comp measurable_outer).snd

/-- The graph of the two ring maps over a cut. -/
abbrev Gr : Set (AnnularCut × Maps × Code) := Graph ga gb gc gs

theorem measurableSet_Gr : MeasurableSet Gr :=
  GARing.measurableSet_graph measurable_ga measurable_gb measurable_gc measurable_gs

/-! ### Curves -/

theorem finish_mem_trace (A : Curve) : A.finish ∈ A.trace := ⟨1, unitInterval.one_mem, rfl⟩

theorem start_mem_trace (A : Curve) : A.start ∈ A.trace := ⟨0, unitInterval.zero_mem, rfl⟩

theorem isPreconnected_trace (A : Curve) : IsPreconnected A.trace := by
  rw [trace_eq]
  exact isPreconnected_Icc.image _ (continuous_run A).continuousOn

theorem isClosed_trace (A : Curve) : IsClosed A.trace := (isCompact_trace A).isClosed

theorem prefix_start (e : PlaneRay) (he : e.generated) (T : ℝ) : (e.prefixTo T).start = pt 0 := by
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
      unitInterval := by
    intro t ht
    obtain ⟨h0, -, hη, -⟩ := he T
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      have hval : (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t))) 0 = pt 0 :=
        if_pos le_rfl
      unfold ContinuousWithinAt
      rw [hval]
      refine Tendsto.if ?_ ?_
      · exact tendsto_const_nhds
      · have h1 : Tendsto (fun t : ℝ => T + Real.log t) (𝓝[unitInterval] 0 ⊓ 𝓟 {t | ¬t ≤ 0}) atBot := by
          refine tendsto_atBot_add_const_left _ T (Real.tendsto_log_nhdsGT_zero.mono_left ?_)
          refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (inf_le_right.trans ?_)
          exact principal_mono.2 fun t ht => not_le.1 ht
        exact (continuous_pt.tendsto 0).comp (h0.comp h1)
    · have hmaps : MapsTo (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) (Iic T) := by
        intro u hu
        have := Real.log_nonpos (le_of_lt hu.2) hu.1.2
        simp only [mem_Iic]
        linarith
      have hl : ContinuousWithinAt (fun u : ℝ => T + Real.log u) (unitInterval ∩ Ioi 0) t :=
        (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
      have h1 : ContinuousWithinAt (fun u : ℝ => pt (e.η (T + Real.log u))) (unitInterval ∩ Ioi 0) t :=
        continuous_pt.continuousAt.comp_continuousWithinAt
          (ContinuousWithinAt.comp (f := fun u : ℝ => T + Real.log u) (hη _ (hmaps ⟨ht, h⟩)) hl hmaps)
      have h2 : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (T + Real.log t)))
          (unitInterval ∩ Ioi 0) t :=
        h1.congr (fun u hu => if_neg (not_le.2 hu.2)) (if_neg (not_le.2 h))
      exact (continuousWithinAt_inter (isOpen_Ioi.mem_nhds h)).1 h2
  have := IGBlueprint.Lib.N4_3Rep.start_ofFun hcont
  exact this.trans (if_pos le_rfl)

/-! ### From the code to the ring map of a cut -/

theorem continuousOn_clamp : ContinuousOn clamp (closedBall (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  have : (closedBall (0 : ℂ) 1).domRestrict clamp = id := by
    funext z
    exact Subtype.ext (clamp_of_mem z.2)
  rw [this]
  exact continuous_id

theorem continuousOn_G (f : Maps) : ContinuousOn (fun w => f (clamp w)) (closedBall (0 : ℂ) 1) :=
  f.continuous.comp_continuousOn continuousOn_clamp

theorem mem_closure_of_not_mem {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {F : Set X} (hF : IsOpen F) {x q : X} (h : q ∈ closure (connectedComponentIn F x))
    (hq : q ∈ F) : q ∈ connectedComponentIn F x := by
  have hN : IsOpen (connectedComponentIn F q) := hF.connectedComponentIn
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ hN (mem_connectedComponentIn hq)
  rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
  exact mem_connectedComponentIn hq

theorem pt_isOpenMap : IsOpenMap pt := OnePoint.isOpenEmbedding_coe.isOpenMap

/-- What the code of a cut gives about the cut. -/
structure Built (x : AnnularCut) (f : Maps) (κ : Code) (m : SphereMap) : Prop where
  ext : Extended m (pt '' ann (Real.exp (-x.modulus))) x.region
  val : ∀ z ∈ ann (Real.exp (-x.modulus)), m (pt z) = f (clamp (kfun κ x.modulus z))
  out : ∀ z ∉ closure (pt '' ann (Real.exp (-x.modulus))), m z = pole

theorem ring_reverse (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (h1 : x.outer.paths.1.finish = pole) (h2 : x.outer.paths.2.finish = pole)
    (hst : x.stub.start = pt 0) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus)))) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ (∃ m, Built x f κ m) ∧
      x.region = (fun w => f (clamp w)) '' (kfun κ x.modulus '' ann (Real.exp (-x.modulus))) := by
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set r : ℝ := Real.exp (-x.modulus) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ x.modulus with hk
  set U := connectedComponentIn x.stub.traceᶜ pole with hU
  have hfill : x.fill = Uᶜ := rfl
  have hreg : x.outer.region = region ga gb x := rfl
  have hcutcl : IsClosed (cut ga gb x) := isClosed_cut x
  have hcutpre : IsPreconnected (cut ga gb x) :=
    IsPreconnected.union pole (h1 ▸ finish_mem_trace _) (h2 ▸ finish_mem_trace _)
      (isPreconnected_trace _) (isPreconnected_trace _)
  have hpns : pole ∉ x.stub.trace := fun h => disjoint_left.1 hdisj h hp
  have hcutU : cut ga gb x ⊆ U :=
    hcutpre.subset_connectedComponentIn hp fun q hq hqs => disjoint_left.1 hdisj hqs hq
  have hstubfill : x.stub.trace ⊆ Uᶜ := fun q hq hqU => (connectedComponentIn_subset _ _ hqU) hq
  have h0stub : pt 0 ∈ x.stub.trace := hst ▸ start_mem_trace _
  have hUo : IsOpen U := (isClosed_trace _).isOpen_compl.connectedComponentIn
  have hfc : IsCompact x.fill := hfill ▸ hUo.isClosed_compl.isCompact
  have hfillconn : IsConnected Uᶜ :=
    IGBlueprint.Lib.SphereTopology.isConnected_compl_of_isComp (C := x.stub.trace) (U := U)
      (isClosed_trace _) ⟨⟨_, h0stub⟩, isPreconnected_trace _⟩ ⟨pole, hpns, rfl⟩
  have hfillsub : x.fill ⊆ x.outer.region := by
    rw [hfill, hreg]
    exact hfillconn.isPreconnected.subset_connectedComponentIn (hstubfill h0stub)
      fun q hq hqc => hq (hcutU hqc)
  refine ⟨hfillsub, hfc, ?_⟩
  -- the ring map `k` and its image
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hKcl : IsClosed (K gc x f) := (isCompact_K gc x f).isClosed
  have hspec := image_spec hKcl hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCK : ∀ w ∈ C, w ∉ K gc x f := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).2
  set G : ℂ → Sph := fun w => f (clamp w) with hGdef
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, G w = pt (fval f w) := fun w hw => (pt_fval hp hdk hw).symm
  have hGim : G '' ball 0 1 = region ga gb x := by
    rw [← image_disc hp hdk, image_image]
    exact image_congr hGpt
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn G (ball 0 1) := by
    intro a ha b hb h
    rw [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  have hann : IsOpen (ann r) := isOpen_ann r
  have hkd : DifferentiableOn ℂ k (ann r) := hring.holo
  have hCo : IsOpen C := isOpen_image_of_injOn hann hkd hring.inj hann Subset.rfl
  have hGopen : ∀ W : Set ℂ, IsOpen W → W ⊆ ball 0 1 → IsOpen (G '' W) := by
    intro W hW hWb
    have : G '' W = pt '' (fval f '' W) := by
      rw [image_image]
      exact image_congr fun w hw => hGpt w (hWb hw)
    rw [this]
    exact pt_isOpenMap _ (isOpen_image_of_injOn isOpen_ball hfd hfi hW hWb)
  have hregcl : IsClosed (cut ga gb x) := hcutcl
  have hrego : IsOpen (region ga gb x) := isOpen_region hp
  have hfront : ∀ q ∈ closure (region ga gb x), q ∉ region ga gb x → q ∈ cut ga gb x := by
    intro q hq hqn
    by_contra h
    exact hqn (mem_closure_of_not_mem hcutcl.isOpen_compl hq h)
  have hGcont := continuousOn_G f
  have hGCsubR : G '' C ⊆ region ga gb x := hGim ▸ image_mono hCb
  have hGCstub : G '' C ⊆ x.stub.traceᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact hCK w hw ⟨ball_subset_closedBall (hCb hw), h⟩
  have hGCpre : IsPreconnected (G '' C) := by
    refine (IsPreconnected.image ?_ k hkd.continuousOn).image G
      (hGcont.mono (hCb.trans ball_subset_closedBall))
    exact isPreconnected_ring hr0.le
  have hGCU : G '' C ⊆ U := by
    have h1mem : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1cl : (1 : ℂ) ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact h1mem
    have hG1 : G 1 ∈ closure (region ga gb x) := by
      rw [← hGim]
      exact ((hGcont 1 h1mem).mono ball_subset_closedBall).mem_closure_image h1cl
    have hG1n : G 1 ∉ region ga gb x :=
      hdk.edge (clamp 1) (by rw [clamp_of_mem h1mem]; exact norm_one)
    have hG1U : G 1 ∈ U := hcutU (hfront _ hG1 hG1n)
    have hev : ∀ᶠ w in 𝓝[closedBall (0 : ℂ) 1] 1, G w ∈ U :=
      (hGcont 1 h1mem).preimage_mem_nhdsWithin (hUo.mem_nhds hG1U)
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hev
    set t : ℝ := max (1 - ε / 2) ((ρ' + 1) / 2) with ht
    have ht1 : t < 1 := max_lt (by linarith) (by linarith)
    have htρ : ρ' < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht0 : 0 ≤ t := hρ'0.trans htρ.le
    have htε : 1 - ε < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have htn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
    have htC : (t : ℂ) ∈ C := hspec.2 ⟨htn.symm ▸ htρ, htn.symm ▸ ht1⟩
    have htU : G t ∈ U := by
      refine hεU ⟨?_, mem_closedBall_zero_iff.2 (htn.symm ▸ ht1.le)⟩
      have : (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [mem_ball, dist_eq_norm, this, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have := hGCpre.subset_connectedComponentIn (mem_image_of_mem G htC) hGCstub
    rwa [← connectedComponentIn_eq htU] at this
  have hRUG : region ga gb x ∩ U ⊆ G '' C := by
    rintro q ⟨hqR, hqU⟩
    have hRUo : IsOpen (region ga gb x ∩ U) := hrego.inter hUo
    set W := connectedComponentIn (region ga gb x ∩ U) q with hW
    have hWo : IsOpen W := hRUo.connectedComponentIn
    have hqW : q ∈ W := mem_connectedComponentIn ⟨hqR, hqU⟩
    have hWsub : W ⊆ region ga gb x ∩ U := connectedComponentIn_subset _ _
    have hpoleU : pole ∈ U := mem_connectedComponentIn hpns
    have hpoleR : pole ∉ region ga gb x := fun h => (connectedComponentIn_subset _ _ h) hp
    have hex : ∃ p ∈ U, p ∈ closure W ∧ p ∉ W := by
      by_contra h
      push Not at h
      have hcov : U ⊆ W ∪ (closure W)ᶜ := fun p hpU => by
        by_cases hc : p ∈ closure W
        · exact Or.inl (h p hpU hc)
        · exact Or.inr hc
      have := isPreconnected_connectedComponentIn.subset_left_of_subset_union (s := U) hWo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hcov
        ⟨q, hqU, hqW⟩
      exact hpoleR (hWsub (this hpoleU)).1
    obtain ⟨p, hpU, hpcl, hpW⟩ := hex
    have hpR : p ∉ region ga gb x := by
      intro hpR
      exact hpW (mem_closure_of_not_mem hRUo hpcl ⟨hpR, hpU⟩)
    have hcpt : IsCompact (G '' closedBall 0 ρ') :=
      (isCompact_closedBall _ _).image_of_continuousOn
        (hGcont.mono (closedBall_subset_closedBall hρ'1.le))
    have hpn : p ∉ G '' closedBall 0 ρ' := fun h => by
      refine hpR (hGim ▸ ?_)
      exact image_mono (closedBall_subset_ball hρ'1) h
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hpcl _ hcpt.isClosed.isOpen_compl hpn
    have hmeet : (W ∩ G '' C).Nonempty := by
      have hzR := (hWsub hz2).1
      rw [← hGim] at hzR
      obtain ⟨w, hw, rfl⟩ := hzR
      refine ⟨_, hz2, mem_image_of_mem G (hspec.2 ⟨?_, mem_ball_zero_iff.1 hw⟩)⟩
      by_contra h
      exact hz1 (mem_image_of_mem G (mem_closedBall_zero_iff.2 (not_lt.1 h)))
    have hWGC : W ⊆ G '' C := by
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
        (hGopen C hCo hCb) hmeet ?_
      rintro q' ⟨hq'cl, hq'W⟩
      have hq'R := (hWsub hq'W).1
      rw [← hGim] at hq'R
      obtain ⟨w0, hw0, rfl⟩ := hq'R
      refine mem_image_of_mem G (hspec.1 ⟨?_, hw0, fun hK => ?_⟩)
      · refine mem_closure_iff.2 fun N hN hw0N => ?_
        have hNo := hGopen (N ∩ ball 0 1) (hN.inter isOpen_ball) inter_subset_right
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hq'cl _ hNo
          (mem_image_of_mem G ⟨hw0N, hw0⟩)
        obtain ⟨a, ha, rfl⟩ := hy1
        obtain ⟨b, hb, hab⟩ := hy2
        have := hGi (hCb hb) ha.2 hab
        exact ⟨a, ha.1, this ▸ hb⟩
      · exact (connectedComponentIn_subset _ _ (hWsub hq'W).2) hK.2
    exact hWGC hqW
  have hxreg : x.region = G '' C := by
    have : x.region = region ga gb x ∩ U := by
      show x.outer.region \ x.fill = _
      rw [hfill, hreg, Set.sdiff_compl]
    rw [this]
    exact Subset.antisymm hRUG (subset_inter hGCsubR hGCU)
  refine ⟨?_, hxreg⟩
  -- the extension to the closed ring
  set kb : ℂ → ℂ := extendFrom (ann r) k with hkb
  have hlim : ∀ z ∈ closure (ann r), ∃ y, Tendsto k (𝓝[ann r] z) (𝓝 y) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    have hc : Cauchy (𝓝[ann r] z) := cauchy_nhds.mono nhdsWithin_le_nhds
    have hm : Cauchy (map k (𝓝[ann r] z)) := hc.map_of_le huc inf_le_right
    exact CompleteSpace.complete hm
  have hkbc : ContinuousOn kb (closure (ann r)) := continuousOn_extendFrom Subset.rfl hlim
  have hkbk : ∀ z ∈ ann r, kb z = k z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hkd.continuousOn z hz)
  have hkbB : MapsTo kb (closure (ann r)) (closedBall 0 1) := by
    intro z hz
    have : (𝓝[ann r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
    obtain ⟨y, hy⟩ := hlim z hz
    have he : kb z = y := extendFrom_eq hz hy
    rw [he]
    refine isClosed_closedBall.mem_of_tendsto hy (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
    exact ball_subset_closedBall (hring.maps hw).1
  set m : SphereMap := fun q => if q ∈ pt '' closure (ann r) then f (clamp (kb (value q))) else pole
    with hm
  have hmpt : ∀ z ∈ closure (ann r), m (pt z) = G (kb z) := fun z hz => by
    show (if pt z ∈ pt '' closure (ann r) then _ else _) = _
    rw [if_pos (mem_image_of_mem pt hz)]
    rfl
  have hmann : ∀ z ∈ ann r, m (pt z) = G (k z) := fun z hz => by
    rw [hmpt z (subset_closure hz), hkbk z hz]
  have hccl : IsCompact (closure (ann r)) := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (fun z hz => ?_) isClosed_closedBall)
    exact mem_closedBall_zero_iff.2 hz.2.le
  have hptcl : closure (pt '' ann r) ⊆ pt '' closure (ann r) :=
    closure_minimal (image_mono subset_closure) (hccl.image continuous_pt).isClosed
  have hmcont : ContinuousOn m (pt '' closure (ann r)) := by
    refine (OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_image_iff).2 ?_
    refine (hGcont.comp hkbc hkbB).congr fun z hz => ?_
    exact hmpt z hz
  have hringne : (ann r).Nonempty := by
    refine ⟨(((r + 1) / 2 : ℝ) : ℂ), ?_⟩
    have : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨by rw [this]; linarith, by rw [this]; linarith⟩
  have hmim : m '' (pt '' ann r) = G '' C := by
    rw [image_image, hC, image_image]
    exact image_congr hmann
  refine ⟨m, ⟨⟨?_, ?_, ?_, hmcont.mono ((image_mono subset_closure)), ?_⟩, hmcont.mono hptcl⟩,
    hmann, ?_⟩
  · exact ⟨pt_isOpenMap _ hann, (hringne.image pt), (isPreconnected_ring hr0.le).image _
      continuous_pt.continuousOn⟩
  · rw [hxreg]
    exact ⟨hGopen C hCo hCb, (hringne.image k).image G, hGCpre⟩
  · rw [hxreg, ← hmim]
    refine InjOn.bijOn_image ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [hmann a ha, hmann b hb] at h
    exact congrArg pt (hring.inj ha hb (hGi (hring.maps ha).1 (hring.maps hb).1 h))
  · intro z hz _
    have hz' : z ∈ ann r := by
      obtain ⟨a, ha, h⟩ := hz
      exact OnePoint.coe_injective h ▸ ha
    have heq : localCoord m =ᶠ[𝓝 z] fval f ∘ k := by
      filter_upwards [hann.mem_nhds hz'] with w hw
      show value (m (pt w)) = fval f (k w)
      rw [hmann w hw]
      rfl
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (hfd.differentiableAt (isOpen_ball.mem_nhds (hring.maps hz').1)).comp z
      (hkd.differentiableAt (hann.mem_nhds hz'))
  · intro z hz
    exact if_neg fun h => hz (by
      obtain ⟨a, ha, rfl⟩ := h
      exact image_closure_subset_closure_image continuous_pt (mem_image_of_mem pt ha))

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem pole_mem_cut {x : AnnularCut} (h : x.outer.good) : pole ∈ cut ga gb x :=
  Or.inl (h.1 ▸ finish_mem_trace x.outer.paths.1)

/-- The chart of the outer domain, read on the closed disc. -/
theorem chart_data {x : AnnularCut} (h : x.outer.good) :
    ∃ f : Maps, DiskGood ga gb x f ∧ ∀ w : Ball, f w = x.outer.diskChart (pt (w : ℂ)) :=
  GAMarked.exists_chart ga gb x x.outer.diskChart (pole_mem_cut h) h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1

/-- The points of the ring which approach the tip. -/
noncomputable def tipSeq (s d : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((d : ℂ) * Complex.I + ((s / (n + 2) : ℝ) : ℂ) - (s : ℂ))

theorem measurable_tipSeq (n : ℕ) : Measurable fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
  have h : Continuous fun q : ℝ × ℝ => tipSeq q.1 q.2 n := by
    unfold tipSeq
    fun_prop
  exact h.measurable

theorem tipSeq_mem {s d : ℝ} (hs : 0 < s) (n : ℕ) : tipSeq s d n ∈ ann (Real.exp (-s)) := by
  have hn : ‖tipSeq s d n‖ = Real.exp (s / (n + 2) - s) := by
    rw [tipSeq, Complex.norm_exp]
    congr 1
    rw [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, zero_add,
      Complex.ofReal_re, Complex.ofReal_re]
  have h1 : 0 < s / (n + 2) := div_pos hs (by positivity)
  have h2 : s / (n + 2) < s := div_lt_self hs (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  refine ⟨?_, ?_⟩
  · rw [hn]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [hn]
    exact Real.exp_lt_one_iff.2 (by linarith)

theorem tipSeq_tendsto (s d : ℝ) :
    Tendsto (tipSeq s d) atTop (𝓝 (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) := by
  have h0 : Tendsto (fun n : ℕ => s / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => (((s / (n + 2) : ℝ)) : ℂ)) atTop (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).comp h0
  have h2 := (((tendsto_const_nhds (x := (d : ℂ) * Complex.I)).add h1).sub
    (tendsto_const_nhds (x := (s : ℂ)))).cexp
  rw [add_zero] at h2
  exact h2

/-- A map continuous on the closed ring is read at the tip along the sequence. -/
theorem tip_limit {s d : ℝ} (hs : 0 < s) {m : SphereMap}
    (hm : ContinuousOn m (closure (pt '' ann (Real.exp (-s))))) :
    Tendsto (fun n => m (pt (tipSeq s d n))) atTop
      (𝓝 (m (pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))))) := by
  have h1 : Tendsto (fun n => pt (tipSeq s d n)) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ)))) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.tendsto _).comp (tipSeq_tendsto s d),
      Eventually.of_forall fun n => mem_image_of_mem pt (tipSeq_mem hs n)⟩
  have h2 : pt (Complex.exp ((d : ℂ) * Complex.I - (s : ℂ))) ∈ closure (pt '' ann (Real.exp (-s))) :=
    mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
  exact ((hm _ h2).mono subset_closure).tendsto.comp h1

theorem ring_forward (x : AnnularCut) (hm : x.marked) :
    ∃ (f : Maps) (κ : Code), (x, f, κ) ∈ Gr ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) ∧
      UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))) ∧
      Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
        (𝓝 x.stub.finish) ∧
      x.stub.start = pt 0 ∧ Disjoint x.stub.trace (cut ga gb x) := by
  obtain ⟨hgood, hfill, hfc, hs, hext, htip, -, ⟨e, he, hstub, -⟩, hfit⟩ := hm
  have hst : x.stub.start = pt 0 := by
    rw [hstub]
    exact prefix_start e he _
  have h0fill : pt 0 ∈ x.fill := fun h => by
    have h0 : pt 0 ∈ x.stub.trace := hst ▸ start_mem_trace _
    exact (connectedComponentIn_subset _ _ h) h0
  obtain ⟨f, κ, hG, -, hval, huc⟩ := GAMarked.exists_code ga gb gc gs x x.outer.diskChart x.map
    (pole_mem_cut hgood) hgood.2.2.1 hgood.2.2.2.1 hgood.2.2.2.2.1 hgood.2.2.2.2.2.1 hs h0fill
    hfill hfc hext hfit.1 hfit.2.2
  refine ⟨f, κ, hG, hval, huc, ?_, hst, ?_⟩
  · have := tip_limit hs (d := x.driver) (m := x.map) hext.2
    have h2 : x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (x.modulus : ℂ)))) =
        x.stub.finish := htip
    rw [h2] at this
    exact this.congr fun n => hval _ (tipSeq_mem hs n)
  · refine disjoint_left.2 fun q hq hqc => ?_
    have h1 : q ∈ x.fill := fun h => (connectedComponentIn_subset _ _ h) hq
    exact (connectedComponentIn_subset _ _ (hfill h1)) hqc

/-! ### The ring map chosen by `AnnularCut.map` is the one of the code -/

/-- The property which `AnnularCut.map` asks for. -/
noncomputable def mapProp (x : AnnularCut) (f : SphereMap) : Prop :=
  Extended f (pt '' AnnularCut.ring x.modulus) x.region ∧
    Tendsto (fun w : ℂ => localCoord (InverseOn x.outer.diskChart disc)
        (value (f (pt (Complex.exp (w - (x.modulus : ℂ)))))))
      (𝓝[x.openStrip] (x.modulus : ℂ)) (𝓝 1) ∧
    ∀ z ∉ closure (pt '' AnnularCut.ring x.modulus), f z = pole

theorem map_eq_epsilon (x : AnnularCut) : x.map = Classical.epsilon (mapProp x) := rfl

theorem inverse_disc {D : SphereMap} {U : Region} (hD : Extended D disc U) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : InverseOn D disc (D (pt w)) = pt w := by
  have hmem : pt w ∈ disc := by
    unfold disc
    exact mem_image_of_mem pt hw
  have h : ∃ y, y ∈ disc ∧ D y = D (pt w) := ⟨pt w, hmem, rfl⟩
  have := Classical.epsilon_spec h
  exact hD.1.2.2.1.injOn this.1 hmem this.2

theorem strip_to_ring {s y : ℝ} (hs : 0 < s) :
    Tendsto (fun w : ℂ => Complex.exp (w - (s : ℂ)))
      (𝓝[strip s] ((s : ℂ) + y * Complex.I))
      (𝓝[ann (Real.exp (-s))] Complex.exp (y * Complex.I)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun w hw => ?_⟩
  · have h : Continuous fun w : ℂ => Complex.exp (w - (s : ℂ)) := by fun_prop
    have h2 := h.tendsto ((s : ℂ) + y * Complex.I)
    rw [add_sub_cancel_left] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
      rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
    refine ⟨?_, ?_⟩
    · rw [hn]
      exact Real.exp_lt_exp.2 (by linarith [hw.1])
    · rw [hn]
      exact Real.exp_lt_one_iff.2 (by linarith [hw.2])

theorem ring_to_strip {s : ℝ} (hs : 0 < s) :
    Tendsto (fun z : ℂ => (s : ℂ) + Complex.log z) (𝓝[ann (Real.exp (-s))] 1)
      (𝓝[strip s] (s : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, mem_of_superset self_mem_nhdsWithin fun z hz => ?_⟩
  · have h : ContinuousAt (fun z : ℂ => (s : ℂ) + Complex.log z) 1 :=
      continuousAt_const.add (continuousAt_clog Complex.one_mem_slitPlane)
    have h2 := h.tendsto
    rw [Complex.log_one, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h0 : 0 < ‖z‖ := (Real.exp_pos _).trans hz.1
    have h1 : -s < Real.log ‖z‖ := (Real.lt_log_iff_exp_lt h0).2 hz.1
    have h2 : Real.log ‖z‖ < 0 := Real.log_neg h0 hz.2
    have h3 : ((s : ℂ) + Complex.log z).re = s + Real.log ‖z‖ := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.log_re]
    show ((s : ℂ) + Complex.log z).re ∈ Ioo 0 s
    rw [h3]
    exact ⟨by linarith, by linarith⟩

theorem ring_marked_pre (x : AnnularCut) (f : Maps) (κ : Code) (hG : (x, f, κ) ∈ Gr)
    (hgood : x.outer.good) (hst : x.stub.start = pt 0) (hdisj : Disjoint x.stub.trace (cut ga gb x))
    (huc : UniformContinuousOn (kfun κ x.modulus) (ann (Real.exp (-x.modulus))))
    (htip : Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
      (𝓝 x.stub.finish)) :
    x.fill ⊆ x.outer.region ∧ IsCompact x.fill ∧ 0 < x.modulus ∧
      Extended x.map (pt '' AnnularCut.ring x.modulus) x.region ∧
      x.logPoint (x.driver * Complex.I) = x.stub.finish ∧ x.fits ∧
      (∀ z ∈ ann (Real.exp (-x.modulus)), x.map (pt z) = f (clamp (kfun κ x.modulus z))) := by
  obtain ⟨hfill, hfc, ⟨m, hB⟩, hxreg⟩ := ring_reverse x f κ hG hgood.1 hgood.2.1 hst hdisj huc
  obtain ⟨hp, hdk, han⟩ := hG
  change pole ∈ cut ga gb x at hp
  change DiskGood ga gb x f at hdk
  change AnnGood gc gs x f κ at han
  have hs : 0 < x.modulus := han.pos
  set s : ℝ := x.modulus with hsx
  set r : ℝ := Real.exp (-s) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set k : ℂ → ℂ := kfun κ s with hk
  set D := x.outer.diskChart with hD
  have hDe : Extended D disc (region ga gb x) := hgood.2.2.2.1
  have hfD : ∀ w : Ball, f w = D (pt (w : ℂ)) := by
    obtain ⟨g, hg, hgD⟩ := chart_data hgood
    rw [diskGood_unique hp hdk hg]
    exact hgD
  have hGD : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = D (pt w) := fun w hw => by
    rw [hfD, clamp_of_mem (ball_subset_closedBall hw)]
  have hGpt : ∀ w ∈ ball (0 : ℂ) 1, f (clamp w) = pt (fval f w) := fun w hw =>
    (pt_fval hp hdk hw).symm
  have hfd := differentiableOn_fval hp hdk
  have hfi := injOn_fval hp hdk
  have hGi : InjOn (fun w => f (clamp w)) (ball 0 1) := by
    intro a ha b hb h
    simp only [hGpt a ha, hGpt b hb] at h
    exact hfi ha hb (OnePoint.coe_injective h)
  obtain ⟨ρ, hρ, hKρ, hring⟩ := ringGood han
  change RingGood (K gc x f) r k at hring
  set ρ' := max ρ 0 with hρ'
  have hρ'1 : ρ' < 1 := max_lt hρ one_pos
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hKρ' : ∀ p ∈ K gc x f, ‖p‖ ≤ ρ' := fun p hp => (hKρ p hp).trans (le_max_left _ _)
  have hspec := image_spec (isCompact_K gc x f).isClosed hρ'1 hρ'0 hKρ' hr1 hring
  set C : Set ℂ := k '' ann r with hC
  have hCb : C ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hring.maps hz).1
  have hCo : IsOpen C := isOpen_image_of_injOn (isOpen_ann _) hring.holo hring.inj (isOpen_ann _) Subset.rfl
  -- the hole of the ring map
  set H : Set ℂ := closedBall 0 ρ' \ C with hH
  have hHC : ball (0 : ℂ) 1 \ H = C := by
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ⟨hCb hw, fun h => h.2 hw⟩
    by_contra hwC
    refine hw.2 ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), hwC⟩
    exact hwC (hspec.2 ⟨h, mem_ball_zero_iff.1 hw.1⟩)
  have hHc : IsCompact H := (isCompact_closedBall _ _).diff hCo
  have h0K : (0 : ℂ) ∈ K gc x f := by
    refine ⟨mem_closedBall_self zero_le_one, ?_⟩
    rw [hdk.zero]
    exact hst ▸ start_mem_trace _
  have hHne : H.Nonempty := by
    refine ⟨0, mem_closedBall_self hρ'0, fun h => ?_⟩
    obtain ⟨z, hz, h0⟩ := h
    exact (hring.maps hz).2 (h0 ▸ h0K)
  have hHb : H ⊆ ball 0 1 := sdiff_subset.trans (closedBall_subset_ball hρ'1)
  have hHρ : ∀ p ∈ H, ‖p‖ ≤ ρ' := fun p hp => mem_closedBall_zero_iff.1 hp.1
  have hmk : ∀ z ∈ ann r, m (pt z) = D (pt (k z)) := fun z hz => by
    rw [hB.val z hz, hGD _ (hring.maps hz).1]
  have hinv : ∀ z ∈ ann r, localCoord (InverseOn D disc) (value (m (pt z))) = k z := by
    intro z hz
    have hkz := (hring.maps hz).1
    have h1 : pt (value (m (pt z))) = D (pt (k z)) := by
      rw [hB.val z hz, hGpt _ hkz]
      show pt (fval f (k z)) = D (pt (k z))
      rw [← hGpt _ hkz, hGD _ hkz]
    show value (InverseOn D disc (pt (value (m (pt z))))) = k z
    rw [h1, inverse_disc hDe hkz]
    rfl
  have hPm : mapProp x m := by
    refine ⟨hB.ext, ?_, hB.out⟩
    have h1 := strip_to_ring (y := 0) hs
    rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero] at h1
    refine (hring.base.comp h1).congr' ?_
    refine mem_of_superset self_mem_nhdsWithin fun w hw => ?_
    have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
      have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
        rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hw' : w.re ∈ Ioo 0 s := hw
      exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
        by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
    exact (hinv _ hz).symm
  have hmap : m = x.map := by
    have hP' : mapProp x x.map := by
      rw [map_eq_epsilon]
      exact Classical.epsilon_spec ⟨m, hPm⟩
    set m' := x.map with hm'
    obtain ⟨⟨hext', hcl'⟩, hbase', hout'⟩ := hP'
    change IsUniformization m' (pt '' ann r) x.region at hext'
    change ContinuousOn m' (closure (pt '' ann r)) at hcl'
    obtain ⟨-, -, hbij', -, hdiff'⟩ := hext'
    set k' : ℂ → ℂ := fun z => Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) with hk'
    have hk'spec : ∀ z ∈ ann r, k' z ∈ C ∧ f (clamp (k' z)) = m' (pt z) ∧
        value (m' (pt z)) ∈ fval f '' ball 0 1 := by
      intro z hz
      have h1 : m' (pt z) ∈ x.region := hbij'.mapsTo (mem_image_of_mem pt hz)
      rw [hxreg] at h1
      obtain ⟨w, hw, hwm⟩ := h1
      have hwb := hCb hw
      have hv : value (m' (pt z)) = fval f w := by
        rw [← hwm]
        rfl
      have h2 : k' z = w := by
        show Function.invFunOn (fval f) (ball 0 1) (value (m' (pt z))) = w
        rw [hv]
        exact hfi.leftInvOn_invFunOn hwb
      rw [h2]
      exact ⟨hw, hwm, w, hwb, hv.symm⟩
    have hk'C : ∀ z ∈ ann r, k' z ∈ C := fun z hz => (hk'spec z hz).1
    have hk'holo : DifferentiableOn ℂ k' (ann r) := by
      have h1 : DifferentiableOn ℂ (localCoord m') (ann r) := by
        intro z hz
        refine (hdiff' z (mem_image_of_mem pt hz) ?_).differentiableWithinAt
        rw [← (hk'spec z hz).2.1, hGpt _ (hCb (hk'C z hz))]
        exact OnePoint.coe_ne_infty _
      exact (differentiableOn_invFunOn isOpen_ball hfd hfi).comp h1 fun z hz => (hk'spec z hz).2.2
    have hk'inj : InjOn k' (ann r) := by
      intro a ha b hb h
      have h1 : m' (pt a) = m' (pt b) := by
        rw [← (hk'spec a ha).2.1, ← (hk'spec b hb).2.1, h]
      exact OnePoint.coe_injective
        (hbij'.injOn (mem_image_of_mem pt ha) (mem_image_of_mem pt hb) h1)
    have hk'im : k' '' ann r = C := by
      refine Subset.antisymm (image_subset_iff.2 hk'C) fun w hw => ?_
      have h1 : f (clamp w) ∈ x.region := by
        rw [hxreg]
        exact mem_image_of_mem (fun w => f (clamp w)) hw
      obtain ⟨_, ⟨z, hz, rfl⟩, h2⟩ := hbij'.surjOn h1
      exact ⟨z, hz, hGi (hCb (hk'C z hz)) (hCb hw) ((hk'spec z hz).2.1.trans h2)⟩
    have hk'base : Tendsto k' (𝓝[ann r] 1) (𝓝 1) := by
      refine (hbase'.comp (ring_to_strip hs)).congr' (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hr0.trans hz.1)
      have h1 : Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)) = z := by
        rw [add_sub_cancel_left, Complex.exp_log hz0]
      show localCoord (InverseOn D disc)
        (value (m' (pt (Complex.exp ((s : ℂ) + Complex.log z - (s : ℂ)))))) = k' z
      rw [h1]
      have hkz := hCb (hk'C z hz)
      have h2 : pt (value (m' (pt z))) = D (pt (k' z)) := by
        rw [← (hk'spec z hz).2.1, hGpt _ hkz]
        show pt (fval f (k' z)) = D (pt (k' z))
        rw [← hGpt _ hkz, hGD _ hkz]
      show value (InverseOn D disc (pt (value (m' (pt z))))) = k' z
      rw [h2, inverse_disc hDe hkz]
      rfl
    have hgoodk : ∀ (g : ℂ → ℂ), DifferentiableOn ℂ g (ann r) → InjOn g (ann r) → g '' ann r = C →
        Tendsto g (𝓝[ann r] 1) (𝓝 1) → GAUniq.RingGood H r g := by
      intro g hgh hgi hgim hgb
      have him : g '' ann r = ball 0 1 \ H := hgim.trans hHC.symm
      obtain ⟨ho, hi⟩ := GAMarked.edges hr0 hr1 hHc hHne hHb hgh hgi him hgb
      exact ⟨hgh, hgi, fun z hz => him ▸ mem_image_of_mem g hz, ho, hi, hgb⟩
    have heq : EqOn k' k (ann r) :=
      GAUniq.RingGood.unique hHc.isClosed hρ'1 hHρ hr0 hr1 (hgoodk k' hk'holo hk'inj hk'im hk'base)
        (hgoodk k hring.holo hring.inj rfl hring.base) hring.only
    have h1 : EqOn m m' (pt '' ann r) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hB.val z hz, ← (hk'spec z hz).2.1, heq hz]
    have h2 : EqOn m m' (closure (pt '' ann r)) :=
      h1.of_subset_closure hB.ext.2 hcl' subset_closure Subset.rfl
    funext q
    by_cases hq : q ∈ closure (pt '' ann r)
    · exact h2 hq
    · rw [hB.out q hq]
      exact (hout' q hq).symm
  have hval : ∀ z ∈ ann r, x.map (pt z) = f (clamp (k z)) := fun z hz => by
    rw [← hmap]
    exact hB.val z hz
  have hP : mapProp x x.map := hmap ▸ hPm
  refine ⟨hfill, hfc, hs, hP.1, ?_, ⟨hP.2.1, hP.2.2, fun y hy => ?_⟩, hval⟩
  · show x.map (pt (Complex.exp ((x.driver : ℂ) * Complex.I - (s : ℂ)))) = x.stub.finish
    have h1 := tip_limit hs (d := x.driver) (m := x.map) hP.1.2
    exact tendsto_nhds_unique h1 (htip.congr fun n => (hval _ (tipSeq_mem hs n)).symm)
  · set c : ℂ := Complex.exp ((y : ℂ) * Complex.I) with hc
    have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I y
    have hc1 : c ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
      have h2 : y = n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      have h3 : (0 : ℝ) < n * (2 * π) := h2 ▸ hy.1
      have h4 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by
        rw [one_mul, ← h2]
        exact hy.2
      have h5 : (0 : ℝ) < n := pos_of_mul_pos_left h3 (by positivity)
      have h6 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h4 (by positivity)
      have h7 : 0 < n := by exact_mod_cast h5
      have h8 : n < 1 := by exact_mod_cast h6
      omega
    have hccl : c ∈ closure (ann r) := by
      have h1 := strip_to_ring (y := y) hs
      have : (𝓝[strip s] ((s : ℂ) + y * Complex.I)).NeBot := by
        have h2 : (s : ℂ) + y * Complex.I ∈ closure (strip s) := by
          have h3 : strip s = Ioo 0 s ×ℂ univ := by
            ext w
            simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
          rw [h3, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ,
            Complex.mem_reProdIm]
          simp [hs.le]
        exact mem_closure_iff_nhdsWithin_neBot.1 h2
      exact mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 h1).1 (tendsto_nhdsWithin_iff.1 h1).2
    have : (𝓝[ann r] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hccl
    obtain ⟨u, hu⟩ : ∃ u, Tendsto k (𝓝[ann r] c) (𝓝 u) := by
      have h1 : Cauchy (𝓝[ann r] c) := cauchy_nhds.mono nhdsWithin_le_nhds
      exact CompleteSpace.complete (h1.map_of_le huc inf_le_right)
    have hun : ‖u‖ = 1 := by
      refine le_antisymm ?_ (not_lt.1 fun h => ?_)
      · refine le_of_tendsto hu.norm (mem_of_superset self_mem_nhdsWithin fun z hz => ?_)
        exact (mem_ball_zero_iff.1 (hring.maps hz).1).le
      · obtain ⟨δ, hδ, ho⟩ := hring.outer ((1 - ‖u‖) / 2) (by linarith)
        have h1 : ∀ᶠ z in 𝓝[ann r] c, z ∈ ann r ∧ 1 - δ < ‖z‖ :=
          Filter.Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (show 1 - δ < ‖c‖ by rw [hcn]; linarith)))
        have h2 : 1 - (1 - ‖u‖) / 2 ≤ ‖u‖ :=
          ge_of_tendsto hu.norm (h1.mono fun z hz => (ho z hz.1 hz.2).le)
        linarith
    have hu1 : u ≠ 1 := fun h => hring.only c hcn hc1 (h ▸ hu)
    have huexp : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
      have := Complex.norm_mul_exp_arg_mul_I u
      rwa [hun, Complex.ofReal_one, one_mul] at this
    have harg : u.arg ≠ 0 := fun h => by
      rw [h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at huexp
      exact hu1 huexp.symm
    have hlim : Tendsto x.diskLog (𝓝[x.openStrip] ((x.modulus : ℂ) + y * Complex.I)) (𝓝 u) := by
      refine (hu.comp (strip_to_ring (y := y) hs)).congr'
        (mem_of_superset self_mem_nhdsWithin fun w hw => ?_)
      have hw' : w.re ∈ Ioo 0 s := hw
      have hz : Complex.exp (w - (s : ℂ)) ∈ ann r := by
        have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
          rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
        exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith [hw'.1]),
          by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith [hw'.2])⟩
      show k (Complex.exp (w - (s : ℂ))) =
        localCoord (InverseOn D disc) (value (x.map (pt (Complex.exp (w - (s : ℂ))))))
      rw [← hmap]
      exact (hinv _ hz).symm
    have hπ := Real.pi_pos
    have h2π : fullTurn = 2 * π := rfl
    have hlo := Complex.neg_pi_lt_arg u
    have hhi := Complex.arg_le_pi u
    rcases lt_or_gt_of_ne harg with h | h
    · refine ⟨u.arg + 2 * π, ⟨by linarith, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis (u.arg + 2 * π) = u := by
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, huexp]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
      rw [h1]
      exact hlim
    · refine ⟨u.arg, ⟨h, by rw [h2π]; linarith⟩, ?_⟩
      have h1 : cis u.arg = u := huexp
      rw [h1]
      exact hlim

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### Dense sequences -/

theorem of_denseSeq {X : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X] {U T : Set X}
    (hU : IsOpen U) (hT : IsClosed T) (h : ∀ n, denseSeq X n ∈ U → denseSeq X n ∈ T) : U ⊆ T := by
  refine ((denseRange_denseSeq X).open_subset_closure_inter hU).trans (closure_minimal ?_ hT)
  rintro x ⟨hx, n, rfl⟩
  exact h n hx

/-! ### The strip in coordinates -/

instance : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace

instance : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩

abbrev Dom2 := Ioo (0 : ℝ) 1 × ℝ
abbrev PhiC := C(Dom2, ℂ)

noncomputable def wOf (s : ℝ) (p : Dom2) : ℂ := (((p.1 : ℝ) * s : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

noncomputable def qOf (s : ℝ) (w : ℂ) : Dom2 := (proj (w.re / s), w.im)

theorem wOf_re (s : ℝ) (p : Dom2) : (wOf s p).re = (p.1 : ℝ) * s := by
  simp [wOf]

theorem wOf_im (s : ℝ) (p : Dom2) : (wOf s p).im = p.2 := by
  simp [wOf]

theorem continuous_wOf (s : ℝ) : Continuous (wOf s) := by
  unfold wOf
  fun_prop

theorem wOf_mem {s : ℝ} (hs : 0 < s) (p : Dom2) : wOf s p ∈ strip s := by
  show (wOf s p).re ∈ Ioo 0 s
  rw [wOf_re]
  exact ⟨mul_pos p.1.2.1 hs, mul_lt_of_lt_one_left hs p.1.2.2⟩

theorem div_mem {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : w.re / s ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hw.1 hs, (div_lt_one hs).2 hw.2⟩

theorem wOf_qOf {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ∈ strip s) : wOf s (qOf s w) = w := by
  have h : ((qOf s w).1 : ℝ) = w.re / s := proj_of_mem (div_mem hs hw)
  apply Complex.ext
  · rw [wOf_re, h, div_mul_cancel₀ _ hs.ne']
  · rw [wOf_im]
    rfl

theorem qOf_wOf {s : ℝ} (hs : 0 < s) (p : Dom2) : qOf s (wOf s p) = p := by
  refine Prod.ext (Subtype.ext ?_) (wOf_im s p)
  have h : (wOf s p).re / s = (p.1 : ℝ) := by rw [wOf_re, mul_div_cancel_right₀ _ hs.ne']
  show (proj ((wOf s p).re / s) : ℝ) = p.1
  rw [h, proj_of_mem p.1.2]

theorem continuousOn_qOf {s : ℝ} (hs : 0 < s) : ContinuousOn (qOf s) (strip s) := by
  refine ContinuousOn.prodMk ?_ Complex.continuous_im.continuousOn
  rw [continuousOn_iff_continuous_restrict]
  have h : (strip s).domRestrict (fun w => proj (w.re / s)) =
      fun w : strip s => (⟨(w : ℂ).re / s, div_mem hs w.2⟩ : Ioo (0 : ℝ) 1) := by
    funext w
    exact Subtype.ext (proj_of_mem (div_mem hs w.2))
  rw [h]
  exact ((Complex.continuous_re.comp continuous_subtype_val).div_const s).subtype_mk _

theorem isOpen_strip (s : ℝ) : IsOpen (strip s) := isOpen_Ioo.preimage Complex.continuous_re

theorem neBot_strip {s : ℝ} (hs : 0 < s) {c : ℂ} (hc : c.re ∈ Icc 0 s) : (𝓝[strip s] c).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have h : strip s = Ioo 0 s ×ℂ univ := by
    ext w
    simp [Lib.N79_1Edge.strip, Complex.mem_reProdIm]
  rw [h, Complex.closure_reProdIm, closure_Ioo hs.ne, closure_univ, Complex.mem_reProdIm]
  exact ⟨hc, mem_univ _⟩

/-! ### Limits along the strip as Borel conditions -/

noncomputable def Near (s : ℝ) (Φ : PhiC) (c g : ℂ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, ‖wOf s (denseSeq Dom2 i) - c‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - g‖ ≤ 1 / (m + 1)

theorem near_iff {s : ℝ} (hs : 0 < s) {Φ : ℂ → ℂ} {Φc : PhiC} (h : ∀ p, Φc p = Φ (wOf s p))
    (c g : ℂ) : Tendsto Φ (𝓝[strip s] c) (𝓝 g) ↔ Near s Φc c g := by
  constructor
  · intro ht m
    obtain ⟨δ, hδ, hd⟩ := Metric.tendsto_nhdsWithin_nhds.1 ht (1 / (m + 1)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨n, fun i hi => ?_⟩
    have := hd (wOf_mem hs (denseSeq Dom2 i)) (by rw [dist_eq_norm]; exact hi.trans hn)
    rw [h, ← dist_eq_norm]
    exact this.le
  · intro hN
    refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := hN m
    refine ⟨1 / (n + 1), by positivity, fun {w} hw hd => ?_⟩
    have hsub : {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} ⊆ {p : Dom2 | ‖Φc p - g‖ ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_wOf s).sub continuous_const).norm continuous_const)
        (isClosed_le (Φc.continuous.sub continuous_const).norm continuous_const) hn
    have h1 : qOf s w ∈ {p : Dom2 | ‖wOf s p - c‖ < 1 / (n + 1)} := by
      show ‖wOf s (qOf s w) - c‖ < 1 / (n + 1)
      rw [wOf_qOf hs hw, ← dist_eq_norm]
      exact hd
    have h2 : ‖Φc (qOf s w) - g‖ ≤ 1 / (m + 1) := hsub h1
    rw [h, wOf_qOf hs hw, ← dist_eq_norm] at h2
    exact h2.trans_lt hm

noncomputable def segd (a b : ℝ) (w : ℂ) : ℝ := ‖w - ((max a (min w.im b) : ℝ) : ℂ) * Complex.I‖

theorem continuous_segd (a b : ℝ) : Continuous (segd a b) := by
  unfold segd
  fun_prop

theorem segd_on {a b y : ℝ} (hy : y ∈ Icc a b) : segd a b ((y : ℂ) * Complex.I) = 0 := by
  have h : ((y : ℂ) * Complex.I).im = y := by simp
  rw [segd, h, min_eq_left hy.2, max_eq_right hy.1, sub_self, norm_zero]

noncomputable def SegU (s a b : ℝ) (Φ : PhiC) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
    ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
    ‖Φ (denseSeq Dom2 i) - Φ (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)

noncomputable def SegV (s a b : ℝ) (Φ : PhiC) (dT : Sph → ℝ) : Prop :=
  ∀ m : ℕ, ∃ n : ℕ, ∀ i : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
    dT (pt (Φ (denseSeq Dom2 i))) ≤ 1 / (m + 1)

theorem seg_iff {s a b : ℝ} (hs : 0 < s) (hab : a ≤ b) {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) {dT : Sph → ℝ} (hdc : Continuous dT)
    {Tr : Set Sph} (h0 : ∀ q, dT q = 0 ↔ q ∈ Tr) (hle : ∀ q, ∀ q' ∈ Tr, dT q ≤ dist q q')
    (hnn : ∀ q, 0 ≤ dT q) :
    (∀ y ∈ Icc a b, ∃ z, pt z ∈ Tr ∧ Tendsto Φ (𝓝[strip s] (y * Complex.I)) (𝓝 z)) ↔
      SegU s a b Φc ∧ SegV s a b Φc dT := by
  have hΦq : ∀ w ∈ strip s, Φc (qOf s w) = Φ w := fun w hw => by rw [h, wOf_qOf hs hw]
  constructor
  · intro H
    have key : ∀ m : ℕ, ∃ n : ℕ, ∀ w ∈ strip s, segd a b w < 1 / (n + 1) →
        dT (pt (Φ w)) ≤ 1 / (m + 1) ∧ ∀ w' ∈ strip s, ‖w - w'‖ < 1 / (n + 1) →
          ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m
      set ε : ℝ := 1 / (m + 1) with hε
      have hε0 : 0 < ε := by positivity
      have hloc : ∀ y ∈ Icc a b, ∃ δ > 0, ∃ z, pt z ∈ Tr ∧ ∀ w ∈ strip s,
          ‖w - (y : ℂ) * Complex.I‖ < δ → ‖Φ w - z‖ < ε / 2 ∧ dist (pt (Φ w)) (pt z) < ε := by
        intro y hy
        obtain ⟨z, hz, ht⟩ := H y hy
        have h1 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (Φ w) z < ε / 2 :=
          Metric.tendsto_nhds.1 ht _ (half_pos hε0)
        have h2 : ∀ᶠ w in 𝓝[strip s] ((y : ℂ) * Complex.I), dist (pt (Φ w)) (pt z) < ε :=
          Metric.tendsto_nhds.1 ((continuous_pt.tendsto z).comp ht) _ hε0
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
        refine ⟨δ, hδ, z, hz, fun w hw hd => ?_⟩
        have := hsub ⟨mem_ball_iff_norm.2 hd, hw⟩
        exact ⟨by rw [← dist_eq_norm]; exact this.1, this.2⟩
      choose! δ hδ z hz hd using hloc
      obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun y => ball y (δ y / 4))
        fun y hy => ball_mem_nhds y (by have := hδ y hy; linarith)
      have htne : t.Nonempty := by
        have := hcov (left_mem_Icc.2 hab)
        obtain ⟨y, hy⟩ := mem_iUnion.1 this
        obtain ⟨hyt, -⟩ := mem_iUnion.1 hy
        exact ⟨y, hyt⟩
      set δ0 := t.inf' htne (fun y => δ y / 4) with hδ0
      have hδ0pos : 0 < δ0 := (Finset.lt_inf'_iff htne).2 fun y hy => by
        have := hδ y (ht y hy)
        linarith
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ0pos
      refine ⟨n, fun w hw hseg => ?_⟩
      set y0 := max a (min w.im b) with hy0
      have hy0m : y0 ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 (hcov hy0m)
      obtain ⟨hyt, hyb⟩ := mem_iUnion.1 hy
      have hym := ht y hyt
      have hδy := hδ y hym
      have hδle : δ0 ≤ δ y / 4 := Finset.inf'_le _ hyt
      have hw1 : ‖w - (y : ℂ) * Complex.I‖ < δ y / 2 := by
        have h1 : ‖w - (y0 : ℂ) * Complex.I‖ < δ0 := hseg.trans hn
        have h2 : ‖(y0 : ℂ) * Complex.I - (y : ℂ) * Complex.I‖ < δ y / 4 := by
          rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, ← Real.dist_eq]
          exact hyb
        have h3 := norm_sub_le_norm_sub_add_norm_sub w ((y0 : ℂ) * Complex.I) ((y : ℂ) * Complex.I)
        linarith
      have h1 := hd y hym w hw (by linarith)
      refine ⟨(hle _ _ (hz y hym)).trans h1.2.le, fun w' hw' hww => ?_⟩
      have h2 : ‖w' - (y : ℂ) * Complex.I‖ < δ y := by
        have h3 := norm_sub_le_norm_sub_add_norm_sub w' w ((y : ℂ) * Complex.I)
        rw [norm_sub_rev w' w] at h3
        have h4 := hww.trans hn
        linarith
      have h3 := (hd y hym w' hw' h2).1
      have h4 := norm_sub_le_norm_sub_add_norm_sub (Φ w) (z y) (Φ w')
      rw [norm_sub_rev (z y)] at h4
      linarith [h1.1]
    constructor
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i j hi _ hij => ?_⟩
      rw [h, h]
      exact (hn _ (wOf_mem hs _) hi).2 _ (wOf_mem hs _) hij
    · intro m
      obtain ⟨n, hn⟩ := key m
      refine ⟨n, fun i hi => ?_⟩
      rw [h]
      exact (hn _ (wOf_mem hs _) hi).1
  · rintro ⟨HU, HV⟩ y hy
    set c : ℂ := (y : ℂ) * Complex.I with hc
    have : (𝓝[strip s] c).NeBot := neBot_strip hs (by simp [hc, hs.le])
    have hseg : ∀ n : ℕ, ∀ᶠ w in 𝓝[strip s] c, w ∈ strip s ∧ segd a b w < 1 / (n + 1) ∧
        ‖w - c‖ < 1 / (n + 1) / 2 := by
      intro n
      have h1 : ∀ᶠ w in 𝓝 c, segd a b w < 1 / (n + 1) := by
        refine (continuous_segd a b).continuousAt.eventually_lt_const ?_
        rw [hc, segd_on hy]
        positivity
      have h2 : ∀ᶠ w in 𝓝 c, ‖w - c‖ < 1 / (n + 1) / 2 := by
        filter_upwards [ball_mem_nhds c (show (0 : ℝ) < 1 / (n + 1) / 2 by positivity)] with w hw
        exact mem_ball_iff_norm.1 hw
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.and h2)] with w hw h12
      exact ⟨hw, h12⟩
    have hU : ∀ m n : ℕ, (∀ i j : ℕ, segd a b (wOf s (denseSeq Dom2 i)) < 1 / (n + 1) →
        segd a b (wOf s (denseSeq Dom2 j)) < 1 / (n + 1) →
        ‖wOf s (denseSeq Dom2 i) - wOf s (denseSeq Dom2 j)‖ < 1 / (n + 1) →
        ‖Φc (denseSeq Dom2 i) - Φc (denseSeq Dom2 j)‖ ≤ 1 / (m + 1)) →
        ∀ w ∈ strip s, ∀ w' ∈ strip s, segd a b w < 1 / (n + 1) → segd a b w' < 1 / (n + 1) →
          ‖w - w'‖ < 1 / (n + 1) → ‖Φ w - Φ w'‖ ≤ 1 / (m + 1) := by
      intro m n hn w hw w' hw' h1 h2 h3
      set U : Set (Dom2 × Dom2) := {p | segd a b (wOf s p.1) < 1 / (n + 1) ∧
        segd a b (wOf s p.2) < 1 / (n + 1) ∧ ‖wOf s p.1 - wOf s p.2‖ < 1 / (n + 1)} with hUd
      set T : Set (Dom2 × Dom2) := {p | ‖Φc p.1 - Φc p.2‖ ≤ 1 / (m + 1)} with hTd
      have c1 : Continuous fun p : Dom2 × Dom2 => wOf s p.1 := (continuous_wOf s).comp continuous_fst
      have c2 : Continuous fun p : Dom2 × Dom2 => wOf s p.2 := (continuous_wOf s).comp continuous_snd
      have hUo : IsOpen U :=
        (isOpen_lt ((continuous_segd a b).comp c1) continuous_const).inter
          ((isOpen_lt ((continuous_segd a b).comp c2) continuous_const).inter
            (isOpen_lt (c1.sub c2).norm continuous_const))
      have hTc : IsClosed T := isClosed_le ((Φc.continuous.comp continuous_fst).sub
        (Φc.continuous.comp continuous_snd)).norm continuous_const
      have hsub : U ⊆ T := by
        have hd := (denseRange_denseSeq Dom2).prodMap (denseRange_denseSeq Dom2)
        refine (hd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
        rintro _ ⟨hx, ⟨i, j⟩, rfl⟩
        exact hn i j hx.1 hx.2.1 hx.2.2
      have hm : (qOf s w, qOf s w') ∈ U := by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [wOf_qOf hs hw, wOf_qOf hs hw'] <;> assumption
      have := hsub hm
      change ‖Φc (qOf s w) - Φc (qOf s w')‖ ≤ 1 / (m + 1) at this
      rwa [hΦq w hw, hΦq w' hw'] at this
    have hcauchy : Cauchy (map Φ (𝓝[strip s] c)) := by
      refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨n, hn⟩ := HU m
      refine ⟨_, image_mem_map (hseg n), ?_⟩
      rintro _ ⟨w, ⟨hw, h1, h1'⟩, rfl⟩ _ ⟨w', ⟨hw', h2, h2'⟩, rfl⟩
      have h3 : ‖w - w'‖ < 1 / (n + 1) := by
        have := norm_sub_le_norm_sub_add_norm_sub w c w'
        rw [norm_sub_rev c w'] at this
        linarith
      rw [dist_eq_norm]
      exact (hU m n hn w hw w' hw' h1 h2 h3).trans_lt hm
    obtain ⟨z, hz⟩ := CompleteSpace.complete hcauchy
    have hz' : Tendsto Φ (𝓝[strip s] c) (𝓝 z) := hz
    refine ⟨z, (h0 _).1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hnn _)), hz'⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn⟩ := HV m
    have hsub : {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} ⊆
        {p : Dom2 | dT (pt (Φc p)) ≤ 1 / (m + 1)} :=
      of_denseSeq (isOpen_lt ((continuous_segd a b).comp (continuous_wOf s)) continuous_const)
        (isClosed_le (hdc.comp (continuous_pt.comp Φc.continuous)) continuous_const) hn
    have hlim : Tendsto (fun w => dT (pt (Φ w))) (𝓝[strip s] c) (𝓝 (dT (pt z))) :=
      ((hdc.comp continuous_pt).tendsto z).comp hz'
    have hbound : dT (pt z) ≤ 1 / (m + 1) := by
      refine le_of_tendsto hlim ((hseg n).mono fun w hw => ?_)
      have h1 : qOf s w ∈ {p : Dom2 | segd a b (wOf s p) < 1 / (n + 1)} := by
        show segd a b (wOf s (qOf s w)) < 1 / (n + 1)
        rw [wOf_qOf hs hw.1]
        exact hw.2.1
      have h2 : dT (pt (Φc (qOf s w))) ≤ 1 / (m + 1) := hsub h1
      rwa [hΦq w hw.1] at h2
    linarith

/-! ### Traces of the two sides -/

noncomputable def dTwo (c c' : unitInterval → Sph) (q : Sph) : ℝ := min (infDist q (range c)) (infDist q (range c'))

theorem dTwo_continuous (c c' : unitInterval → Sph) : Continuous (dTwo c c') :=
  (continuous_infDist_pt _).min (continuous_infDist_pt _)

theorem dTwo_nonneg (c c' : unitInterval → Sph) (q : Sph) : 0 ≤ dTwo c c' q :=
  le_min infDist_nonneg infDist_nonneg

theorem dTwo_le (c c' : unitInterval → Sph) (q q' : Sph) (h : q' ∈ range c ∪ range c') :
    dTwo c c' q ≤ dist q q' := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (infDist_le_dist_of_mem h)
  · exact (min_le_right _ _).trans (infDist_le_dist_of_mem h)

theorem dTwo_zero {c c' : unitInterval → Sph} (hc : Continuous c) (hc' : Continuous c') (q : Sph) :
    dTwo c c' q = 0 ↔ q ∈ range c ∪ range c' := by
  have h1 : q ∈ range c ↔ infDist q (range c) = 0 :=
    (isCompact_range hc).isClosed.mem_iff_infDist_zero (range_nonempty c)
  have h2 : q ∈ range c' ↔ infDist q (range c') = 0 :=
    (isCompact_range hc').isClosed.mem_iff_infDist_zero (range_nonempty c')
  rw [mem_union, h1, h2, dTwo]
  have a := infDist_nonneg (x := q) (s := range c)
  have b := infDist_nonneg (x := q) (s := range c')
  constructor
  · intro h
    rcases le_total (infDist q (range c)) (infDist q (range c')) with h3 | h3
    · exact Or.inl (by rwa [min_eq_left h3] at h)
    · exact Or.inr (by rwa [min_eq_right h3] at h)
  · rintro (h | h)
    · rw [h, min_eq_left b]
    · rw [h, min_eq_right a]

theorem infDist_range_eq {c : unitInterval → Sph} (hc : Continuous c) (q : Sph) :
    infDist q (range c) = ⨅ n : ℕ, dist q (c (denseSeq unitInterval n)) := by
  have hbdd : BddBelow (range fun n : ℕ => dist q (c (denseSeq unitInterval n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  refine le_antisymm (le_ciInf fun n => infDist_le_dist_of_mem (mem_range_self _)) ?_
  refine (le_infDist (range_nonempty c)).2 ?_
  rintro _ ⟨u, rfl⟩
  have hsub : (univ : Set unitInterval) ⊆
      {v | (⨅ n : ℕ, dist q (c (denseSeq unitInterval n))) ≤ dist q (c v)} :=
    of_denseSeq isOpen_univ (isClosed_le continuous_const (continuous_const.dist hc))
      fun n _ => ciInf_le hbdd n
  exact hsub (mem_univ u)

theorem finish_ofFun {F : ℝ → Sph} (hF : ContinuousOn F unitInterval) :
    (Curve.ofFun F).finish = F 1 := by
  have h : Curve.ofFun F = Curve.ofRaw ⟨unitInterval.restrict F, hF.restrict⟩ :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  rw [h, IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
  rfl

theorem finish_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).finish = g c.finish :=
  finish_ofFun (hg.comp (continuous_run c)).continuousOn

theorem start_map (c : Curve) {g : Sph → Sph} (hg : Continuous g) : (c.map g).start = g c.start :=
  IGBlueprint.Lib.N4_3Rep.start_ofFun (hg.comp (continuous_run c)).continuousOn

theorem trace_join {a b : Curve} (h : a.finish = b.start) : (a.join b).trace = a.trace ∪ b.trace := by
  rw [IGBlueprint.Lib.N1_1J.join_eq,
    IGBlueprint.Lib.N30_2Trace.trace_ofFun (IGBlueprint.Lib.N1_1J.continuous_joinF h).continuousOn]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    split_ifs with h1
    · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨u / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    unfold IGBlueprint.Lib.N1_1J.joinF
    rw [if_pos (by linarith [hu.2])]
    congr 1
    ring
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_pos le_rfl, ← h0]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1]
      exact h
    · refine ⟨(u + 1) / 2, ⟨by linarith, by linarith [hu.2]⟩, ?_⟩
      unfold IGBlueprint.Lib.N1_1J.joinF
      rw [if_neg (by linarith)]
      congr 1
      ring

noncomputable def side1 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side3 (I : AnnularCut) (t : unitInterval) : Sph :=
  pt (((I.force + (t : ℝ) * (I.driver + fullTurn - I.force) : ℝ) : ℂ) * Complex.I)

noncomputable def side2 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := A.run (T * t)

noncomputable def side4 (A : Curve) (T : ℝ) (t : unitInterval) : Sph := atInfinity (deck 1) (A.run (T * t))

theorem continuous_mulI : Continuous (atInfinity fun z : ℂ => z * Complex.I) :=
  (Homeomorph.mulRight₀ Complex.I Complex.I_ne_zero).onePointCongr.continuous

theorem continuous_deck1 : Continuous (atInfinity (deck 1)) :=
  (Homeomorph.addRight ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I)).onePointCongr.continuous

theorem continuous_side1 (I : AnnularCut) : Continuous (side1 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side3 (I : AnnularCut) : Continuous (side3 I) := by
  refine continuous_pt.comp ?_
  fun_prop

theorem continuous_side2 (A : Curve) (T : ℝ) : Continuous (side2 A T) :=
  (continuous_run A).comp (continuous_const.mul continuous_subtype_val)

theorem continuous_side4 (A : Curve) (T : ℝ) : Continuous (side4 A T) :=
  continuous_deck1.comp (continuous_side2 A T)

theorem line_side (x y : ℝ) :
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).trace =
      range (fun t : unitInterval => pt (((x + (t : ℝ) * (y - x) : ℝ) : ℂ) * Complex.I)) ∧
    ((linePiece x y).map (atInfinity fun z => z * Complex.I)).finish = pt ((y : ℂ) * Complex.I) := by
  have hF : ContinuousOn (fun t : ℝ => realPt (x + t * (y - x))) unitInterval := by
    refine (continuous_pt.comp ?_).continuousOn
    fun_prop
  refine ⟨?_, ?_⟩
  · rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_mulI, linePiece,
      IGBlueprint.Lib.N30_2Trace.trace_ofFun hF, image_image, image_eq_range]
    rfl
  · rw [finish_map _ continuous_mulI, linePiece, finish_ofFun hF]
    have h : x + 1 * (y - x) = y := by ring
    rw [h]
    rfl

theorem part_trace_side (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (A.part 0 T).trace = range (side2 A T) := by
  rw [IGBlueprint.Lib.N15_1.trace_part A le_rfl hT0 hT1]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hT0 with h | h
    · have : u = 0 := le_antisymm (h ▸ hu.2) hu.1
      exact ⟨0, by simp [side2, this]⟩
    · refine ⟨⟨u / T, div_nonneg hu.1 hT0, (div_le_one h).2 hu.2⟩, ?_⟩
      show A.run (T * (u / T)) = A.run u
      rw [mul_div_cancel₀ _ h.ne']
  · rintro _ ⟨t, rfl⟩
    exact ⟨T * t, ⟨mul_nonneg hT0 t.2.1, mul_le_of_le_one_right hT0 t.2.2⟩, rfl⟩

theorem piece_traces (I : AnnularCut) (A : Curve) {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hA : A.start = pt ((I.driver : ℂ) * Complex.I)) :
    (I.pieces (A.part 0 T) true).1.trace = range (side1 I) ∪ range (side2 A T) ∧
      (I.pieces (A.part 0 T) true).2.trace = range (side3 I) ∪ range (side4 A T) := by
  have hstart : (A.part 0 T).start = pt ((I.driver : ℂ) * Complex.I) := by
    rw [IGBlueprint.Lib.N1_1J.part_start]
    exact hA
  have h1 := line_side I.force I.driver
  have h3 := line_side I.force (I.driver + fullTurn)
  have j1 : ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).finish =
      (A.part 0 T).start := h1.2.trans hstart.symm
  have j3 : ((linePiece I.force (I.driver + fullTurn)).map
      (atInfinity fun z => z * Complex.I)).finish = (liftShift (A.part 0 T) 1).start := by
    rw [h3.2]
    show _ = ((A.part 0 T).map (atInfinity (deck 1))).start
    rw [start_map _ continuous_deck1, hstart]
    show _ = pt (deck 1 ((I.driver : ℂ) * Complex.I))
    congr 1
    unfold deck
    push_cast
    ring
  have e1 : (I.pieces (A.part 0 T) true).1 =
      ((linePiece I.force I.driver).map (atInfinity fun z => z * Complex.I)).join (A.part 0 T) := rfl
  have e2 : (I.pieces (A.part 0 T) true).2 =
      ((linePiece I.force (I.driver + fullTurn)).map (atInfinity fun z => z * Complex.I)).join
        (liftShift (A.part 0 T) 1) := rfl
  refine ⟨?_, ?_⟩
  · rw [e1, trace_join j1, h1.1, part_trace_side A hT0 hT1]
    rfl
  · rw [e2, trace_join j3, h3.1]
    congr 1
    show ((A.part 0 T).map (atInfinity (deck 1))).trace = _
    rw [IGBlueprint.Lib.N30_2Trace.trace_map _ continuous_deck1, part_trace_side A hT0 hT1,
      ← range_comp]
    rfl

/-! ### The logarithmic coordinate of a marked cut -/

noncomputable def shiftIn (s : ℝ) (w : ℂ) (m : ℕ) : ℂ := w + (((s - w.re) / (m + 2) : ℝ) : ℂ)

theorem shiftIn_tendsto (s : ℝ) (w : ℂ) : Tendsto (shiftIn s w) atTop (𝓝 w) := by
  have h0 : Tendsto (fun n : ℕ => (s - w.re) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
  have h2 := (tendsto_const_nhds (x := w)).add h1
  rw [Complex.ofReal_zero, add_zero] at h2
  exact h2

theorem shiftIn_mem {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) (m : ℕ) :
    shiftIn s w m ∈ strip s := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : 0 < (s - w.re) / (m + 2) := div_pos (by linarith) (by linarith)
  have h3 : (s - w.re) / (m + 2) < s - w.re := div_lt_self (by linarith) (by linarith)
  show (shiftIn s w m).re ∈ Ioo 0 s
  have h4 : (shiftIn s w m).re = w.re + (s - w.re) / (m + 2) := by
    simp only [shiftIn, Complex.add_re, Complex.ofReal_re]
  rw [h4]
  exact ⟨by linarith, by linarith⟩

theorem exp_mem_ann {s : ℝ} {w : ℂ} (hw : w ∈ strip s) :
    Complex.exp (w - (s : ℂ)) ∈ ann (Real.exp (-s)) := by
  have hn : ‖Complex.exp (w - (s : ℂ))‖ = Real.exp (w.re - s) := by
    rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  have h1 : 0 < w.re := hw.1
  have h2 : w.re < s := hw.2
  exact ⟨by rw [hn]; exact Real.exp_lt_exp.2 (by linarith),
    by rw [hn]; exact Real.exp_lt_one_iff.2 (by linarith)⟩

theorem exp_shift_within {s : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < s) :
    Tendsto (fun m => pt (Complex.exp (shiftIn s w m - (s : ℂ)))) atTop
      (𝓝[pt '' ann (Real.exp (-s))] pt (Complex.exp (w - (s : ℂ)))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m =>
    mem_image_of_mem pt (exp_mem_ann (shiftIn_mem h0 h1 m))⟩
  have h : Continuous fun z : ℂ => pt (Complex.exp (z - (s : ℂ))) := by
    refine continuous_pt.comp ?_
    fun_prop
  exact (h.tendsto w).comp (shiftIn_tendsto s w)

theorem logPoint_facts (I : AnnularCut) (hI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) :
    ContinuousOn I.logPoint {w : ℂ | 0 ≤ w.re ∧ w.re < I.modulus} ∧
      ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
        Tendsto (fun m => I.logPoint (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) := by
  have hmem : ∀ w : ℂ, 0 ≤ w.re → w.re < I.modulus →
      pt (Complex.exp (w - (I.modulus : ℂ))) ∈ closure (pt '' ann (Real.exp (-I.modulus))) :=
    fun w h0 h1 => mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).1
      (tendsto_nhdsWithin_iff.1 (exp_shift_within h0 h1)).2
  refine ⟨?_, fun w h0 h1 => ?_⟩
  · have h : Continuous fun z : ℂ => pt (Complex.exp (z - (I.modulus : ℂ))) := by
      refine continuous_pt.comp ?_
      fun_prop
    exact hI.comp h.continuousOn fun w hw => hmem w hw.1 hw.2
  · exact ((hI _ (hmem w h0 h1)).mono subset_closure).tendsto.comp (exp_shift_within h0 h1)

/-! ### The Borel conditions -/

noncomputable def UCk (κ : Code) (s : ℝ) : Prop :=
  ∀ n : ℕ, ∃ i : ℕ, ∀ a b : ℕ,
    ‖unplace s (denseSeq Dom a) - unplace s (denseSeq Dom b)‖ < 1 / (i + 1) →
      ‖κ (denseSeq Dom a) - κ (denseSeq Dom b)‖ ≤ 1 / (n + 1)

theorem uc_iff {κ : Code} {s : ℝ} (hs : 0 < s) :
    UniformContinuousOn (kfun κ s) (ann (Real.exp (-s))) ↔ UCk κ s := by
  have hcu : Continuous (unplace s) := by
    unfold unplace
    fun_prop
  have hk : ∀ p : Dom, kfun κ s (unplace s p) = κ p := fun p => by
    unfold kfun
    rw [(unplace_spec hs p).2]
  constructor
  · intro h n
    obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.1 h (1 / (n + 1)) (by positivity)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ
    refine ⟨i, fun a b hab => ?_⟩
    have := hd _ (unplace_spec hs (denseSeq Dom a)).1 _ (unplace_spec hs (denseSeq Dom b)).1
      (by rw [dist_eq_norm]; exact hab.trans hi)
    rw [hk, hk, dist_eq_norm] at this
    exact this.le
  · intro h
    refine Metric.uniformContinuousOn_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨i, hi⟩ := h n
    refine ⟨1 / (i + 1), by positivity, fun z hz z' hz' hd => ?_⟩
    set U : Set (Dom × Dom) := {p | ‖unplace s p.1 - unplace s p.2‖ < 1 / (i + 1)} with hUd
    set T : Set (Dom × Dom) := {p | ‖κ p.1 - κ p.2‖ ≤ 1 / (n + 1)} with hTd
    have hUo : IsOpen U :=
      isOpen_lt ((hcu.comp continuous_fst).sub (hcu.comp continuous_snd)).norm continuous_const
    have hTc : IsClosed T := isClosed_le
      ((κ.continuous.comp continuous_fst).sub (κ.continuous.comp continuous_snd)).norm
      continuous_const
    have hsub : U ⊆ T := by
      have hdd := (denseRange_denseSeq Dom).prodMap (denseRange_denseSeq Dom)
      refine (hdd.open_subset_closure_inter hUo).trans (closure_minimal ?_ hTc)
      rintro _ ⟨hx, ⟨a, b⟩, rfl⟩
      exact hi a b hx
    have hm : (place s z, place s z') ∈ U := by
      show ‖unplace s (place s z) - unplace s (place s z')‖ < 1 / (i + 1)
      rw [unplace_place hs hz, unplace_place hs hz', ← dist_eq_norm]
      exact hd
    have h2 : ‖κ (place s z) - κ (place s z')‖ ≤ 1 / (n + 1) := hsub hm
    rw [dist_eq_norm]
    exact h2.trans_lt hn

theorem disjoint_iff_far (x : AnnularCut) :
    Disjoint x.stub.trace (cut ga gb x) ↔ ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace := by
  have hne : x.stub.trace.Nonempty := ⟨_, start_mem_trace _⟩
  constructor
  · intro h
    have hc : IsCompact (cut ga gb x) := (isCompact_trace _).union (isCompact_trace _)
    have hcne : (cut ga gb x).Nonempty := ⟨_, Or.inl (start_mem_trace (ga x))⟩
    obtain ⟨q, hq, hmin⟩ := hc.exists_isMinOn hcne (continuous_infDist_pt x.stub.trace).continuousOn
    have hpos : 0 < infDist q x.stub.trace :=
      ((isClosed_trace x.stub).notMem_iff_infDist_pos hne).1 fun h' => disjoint_left.1 h h' hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hrun : ∀ (A : Curve) (i : ℕ), A.run (denseSeq unitInterval i) ∈ A.trace := fun A i =>
      ⟨_, (denseSeq unitInterval i).2, rfl⟩
    exact ⟨n, fun i => ⟨hn.le.trans (hmin (Or.inl (hrun _ i))), hn.le.trans (hmin (Or.inr (hrun _ i)))⟩⟩
  · rintro ⟨n, hn⟩
    have key : ∀ A : Curve, (∀ i : ℕ, 1 / ((n : ℝ) + 1) ≤
        infDist (A.run (denseSeq unitInterval i)) x.stub.trace) → ∀ q ∈ A.trace, q ∉ x.stub.trace := by
      intro A hA q hq hqs
      obtain ⟨u, hu, rfl⟩ := hq
      obtain ⟨v, rfl⟩ : ∃ v : unitInterval, (v : ℝ) = u := ⟨⟨u, hu⟩, rfl⟩
      have hsub : (univ : Set unitInterval) ⊆
          {v : unitInterval | 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace} :=
        of_denseSeq isOpen_univ (isClosed_le continuous_const ((continuous_infDist_pt _).comp
          ((continuous_run A).comp continuous_subtype_val))) fun i _ => hA i
      have h1 : 1 / ((n : ℝ) + 1) ≤ infDist (A.run v) x.stub.trace := by
        have := hsub (mem_univ v)
        exact this
      rw [infDist_zero_of_mem hqs] at h1
      exact absurd h1 (not_le.2 (by positivity))
    refine disjoint_left.2 fun q hqs hq => ?_
    rcases hq with hq | hq
    · exact key _ (fun i => (hn i).1) q hq hqs
    · exact key _ (fun i => (hn i).2) q hq hqs

/-- The conditions on the code of a cut under which the cut is marked, apart from the ray. -/
noncomputable def CondE (x : AnnularCut) (f : Maps) (κ : Code) : Prop :=
  x.stub.start = pt 0 ∧
  (∃ n : ℕ, ∀ i : ℕ,
    1 / ((n : ℝ) + 1) ≤ infDist ((ga x).run (denseSeq unitInterval i)) x.stub.trace ∧
    1 / ((n : ℝ) + 1) ≤ infDist ((gb x).run (denseSeq unitInterval i)) x.stub.trace) ∧
  UCk κ x.modulus ∧
  Tendsto (fun n => f (clamp (kfun κ x.modulus (tipSeq x.modulus x.driver n)))) atTop
    (𝓝 x.stub.finish) ∧
  x.force - x.driver ∈ Icc 0 fullTurn

/-- The logarithmic coordinate read from a code. -/
noncomputable def logCode (f : Maps) (κ : Code) (s : ℝ) (z : ℂ) : Sph :=
  f (clamp (kfun κ s (Complex.exp (z - (s : ℂ)))))

noncomputable def box (k : ℕ) : Set Dom2 :=
  {p | 1 / ((k : ℝ) + 3) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 - 1 / ((k : ℝ) + 3) ∧ |p.2| < k + 1}

/-- The stub of the new cut and the parameter at which the line is stopped. -/
noncomputable def CondG (I : AnnularCut) (A : Curve) (J : AnnularCut) (t0 T : ℝ) (G : RawCurve)
    (fI : Maps) (κI : Code) : Prop :=
  t0 ∈ Icc (0 : ℝ) 1 ∧ J.stub.part 0 t0 = I.stub ∧ I.stub ≠ J.stub ∧ T ∈ Ioo (0 : ℝ) 1 ∧
  (∀ n : ℕ, Tendsto (fun m => logCode fI κI I.modulus
      (shiftIn I.modulus (value (A.run (T * (denseSeq unitInterval n : ℝ)))) m)) atTop
    (𝓝 (G (denseSeq unitInterval n)))) ∧
  J.stub = I.stub.join (Curve.ofRaw G)

/-- The strip map. -/
noncomputable def CondP (I : AnnularCut) (A : Curve) (J : AnnularCut) (T : ℝ) (Φ : PhiC)
    (fI : Maps) (κI : Code) (fJ : Maps) (κJ : Code) : Prop :=
  (∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
    (Φ (denseSeq Dom2 i)).re ∈ Icc (I.modulus / (n + 2)) (I.modulus - I.modulus / (n + 2))) ∧
  (∀ i : ℕ, logCode fI κI I.modulus (Φ (denseSeq Dom2 i)) =
    logCode fJ κJ J.modulus (wOf J.modulus (denseSeq Dom2 i))) ∧
  Near J.modulus Φ (J.modulus : ℂ) (I.modulus : ℂ) ∧
  Near J.modulus Φ ((J.driver : ℂ) * Complex.I) (value (A.run T)) ∧
  (SegU J.modulus J.driver J.force Φ ∧
    SegV J.modulus J.driver J.force Φ (dTwo (side1 I) (side2 A T))) ∧
  (SegU J.modulus J.force (J.driver + fullTurn) Φ ∧
    SegV J.modulus J.force (J.driver + fullTurn) Φ (dTwo (side3 I) (side4 A T)))

theorem isOpen_box (k : ℕ) : IsOpen (box k) := by
  have h1 : Continuous fun p : Dom2 => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const))

theorem exists_box (p : Dom2) : ∃ k : ℕ, p ∈ box k := by
  have h0 : 0 < min (p.1 : ℝ) (1 - p.1) := lt_min p.1.2.1 (by linarith [p.1.2.2])
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h0
  obtain ⟨m, hm⟩ := exists_nat_gt |p.2|
  refine ⟨max n m, ?_⟩
  have h1 : (n : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_left n m
  have h2 : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
  have h3 : 1 / (((max n m : ℕ) : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 := h3.trans_lt hn
  have h5 := h4.trans_le (min_le_left _ _)
  have h6 := h4.trans_le (min_le_right _ _)
  exact ⟨h5, by linarith, by linarith⟩

theorem inside_iff {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') {Φ : ℂ → ℂ} {Φc : PhiC}
    (h : ∀ p, Φc p = Φ (wOf s p)) (hΦ : ContinuousOn Φ (strip s)) :
    (∀ w ∈ strip s, Φ w ∈ strip s') ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φc (denseSeq Dom2 i)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := by
  constructor
  · intro H k
    set a : ℝ := 1 / ((k : ℝ) + 3) with ha
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have ha0 : 0 < a := by positivity
    have ha1 : a < 1 - a := by
      have : a ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    set C : Set ℂ := Icc (a * s) ((1 - a) * s) ×ℂ Icc (-((k : ℝ) + 1)) (k + 1) with hC
    have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
    have hCs : C ⊆ strip s := by
      intro w hw
      obtain ⟨⟨h1, h2⟩, -⟩ := hw
      have h3 : 0 < a * s := mul_pos ha0 hs
      have h4 : (1 - a) * s < s := mul_lt_of_lt_one_left hs (by linarith)
      exact ⟨h3.trans_le h1, h2.trans_lt h4⟩
    have hCne : C.Nonempty := by
      refine ⟨((a * s : ℝ) : ℂ), ?_, ?_⟩
      · rw [mem_preimage, Complex.ofReal_re]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right ha1.le hs.le⟩
      · rw [mem_preimage, Complex.ofReal_im]
        exact ⟨by linarith, by linarith⟩
    have hre : ContinuousOn (fun w => (Φ w).re) C :=
      Complex.continuous_re.comp_continuousOn (hΦ.mono hCs)
    obtain ⟨w1, hw1, hmin⟩ := hCc.exists_isMinOn hCne hre
    obtain ⟨w2, hw2, hmax⟩ := hCc.exists_isMaxOn hCne hre
    have m1 := H w1 (hCs hw1)
    have m2 := H w2 (hCs hw2)
    set δ := min (Φ w1).re (s' - (Φ w2).re) with hδ
    have hδ0 : 0 < δ := lt_min m1.1 (sub_pos.2 m2.2)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hδ0 hs')
    refine ⟨n, fun i hi => ?_⟩
    have hmem : wOf s (denseSeq Dom2 i) ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, wOf_re]
        exact ⟨mul_le_mul_of_nonneg_right hi.1.le hs.le, mul_le_mul_of_nonneg_right hi.2.1.le hs.le⟩
      · rw [mem_preimage, wOf_im]
        exact abs_le.1 hi.2.2.le
    have hsmall : s' / (n + 2) ≤ δ := by
      have h1 : s' / ((n : ℝ) + 2) ≤ s' * (1 / ((n : ℝ) + 1)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hs'.le (by positivity) (by linarith)
      have h2 : s' * (1 / ((n : ℝ) + 1)) ≤ s' * (δ / s') := mul_le_mul_of_nonneg_left hn.le hs'.le
      rw [mul_div_cancel₀ _ hs'.ne'] at h2
      exact h1.trans h2
    have l1 : (Φ w1).re ≤ (Φ (wOf s (denseSeq Dom2 i))).re := hmin hmem
    have l2 : (Φ (wOf s (denseSeq Dom2 i))).re ≤ (Φ w2).re := hmax hmem
    have d1 : δ ≤ (Φ w1).re := min_le_left _ _
    have d2 : δ ≤ s' - (Φ w2).re := min_le_right _ _
    rw [h]
    exact ⟨by linarith, by linarith⟩
  · intro H w hw
    obtain ⟨k, hk⟩ := exists_box (qOf s w)
    obtain ⟨n, hn⟩ := H k
    have hsub : box k ⊆ {p | (Φc p).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2))} :=
      of_denseSeq (isOpen_box k) (isClosed_Icc.preimage (Complex.continuous_re.comp Φc.continuous)) hn
    have h1 : (Φc (qOf s w)).re ∈ Icc (s' / (n + 2)) (s' - s' / (n + 2)) := hsub hk
    rw [h, wOf_qOf hs hw] at h1
    have h2 : 0 < s' / ((n : ℝ) + 2) := div_pos hs' (by positivity)
    exact ⟨h2.trans_le h1.1, lt_of_le_of_lt h1.2 (by linarith)⟩

/-! ### Measurability -/

theorem measurable_clamp : Measurable clamp := by
  have h : clamp = fun z => (⟨if z ∈ closedBall (0 : ℂ) 1 then z else 0, by
      split_ifs with hz
      · exact hz
      · exact mem_closedBall_self zero_le_one⟩ : Ball) := by
    funext z
    unfold clamp
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite isClosed_closedBall.measurableSet measurable_id measurable_const).subtype_mk

theorem measurable_proj : Measurable proj := by
  have h : proj = fun u => (⟨if u ∈ Ioo (0 : ℝ) 1 then u else 1 / 2, by
      split_ifs with hu
      · exact hu
      · exact ⟨by norm_num, by norm_num⟩⟩ : Ioo (0 : ℝ) 1) := by
    funext u
    unfold proj
    split_ifs <;> rfl
  rw [h]
  exact (Measurable.ite measurableSet_Ioo measurable_id measurable_const).subtype_mk

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measurable_fclamp {f : Ω → Maps} {z : Ω → ℂ} (hf : Measurable f) (hz : Measurable z) :
    Measurable fun ω => f ω (clamp (z ω)) := by
  have := maps_standard
  have h : Measurable fun p : Maps × Ball => p.1 p.2 := continuous_eval.measurable
  exact h.comp (hf.prodMk (measurable_clamp.comp hz))

theorem measurable_kfun {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ} (hκ : Measurable κ)
    (hs : Measurable s) (hz : Measurable z) : Measurable fun ω => kfun (κ ω) (s ω) (z ω) := by
  have := code_standard
  have h : Measurable fun p : Code × Dom => p.1 p.2 := continuous_eval.measurable
  have hp : Measurable fun ω => place (s ω) (z ω) := by
    refine Measurable.prodMk (measurable_proj.comp ?_) ?_
    · exact ((Real.measurable_log.comp hz.norm).neg).div hs
    · exact Circle.exp.continuous.measurable.comp (Complex.measurable_arg.comp hz)
  exact h.comp (hκ.prodMk hp)

theorem measurable_logCode {f : Ω → Maps} {κ : Ω → Code} {s : Ω → ℝ} {z : Ω → ℂ}
    (hf : Measurable f) (hκ : Measurable κ) (hs : Measurable s) (hz : Measurable z) :
    Measurable fun ω => logCode (f ω) (κ ω) (s ω) (z ω) :=
  measurable_fclamp hf (measurable_kfun hκ hs
    (Complex.measurable_exp.comp (hz.sub (Complex.measurable_ofReal.comp hs))))

theorem measurable_run {A : Ω → Curve} {t : Ω → ℝ} (hA : Measurable A) (ht : Measurable t) :
    Measurable fun ω => (A ω).run (t ω) := by
  have h : Measurable fun p : RawCurve × unitInterval => p.1 p.2 := continuous_eval.measurable
  have e : (fun ω => (A ω).run (t ω)) =
      fun ω => (A ω).rep (projIcc 0 1 zero_le_one (t ω)) := by
    funext ω
    rw [run_eq]
  rw [e]
  have h1 : Measurable fun ω => (A ω).rep :=
    IGBlueprint.Lib.CurveRepMeasurable.measurable_rep.comp hA
  have h2 : Measurable fun ω => projIcc (0 : ℝ) 1 zero_le_one (t ω) :=
    continuous_projIcc.measurable.comp ht
  exact h.comp (h1.prodMk h2)

theorem measurable_value : Measurable value := by
  refine measurable_of_measurable_on_compl_singleton pole ?_
  refine Continuous.measurable ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨q, hq⟩
  induction q using OnePoint.rec with
  | infty => exact (hq rfl).elim
  | coe z =>
    have h : ContinuousAt value (pt z) := by
      rw [pt, OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact ContinuousAt.comp (f := Subtype.val) (x := ⟨pt z, hq⟩) h continuousAt_subtype_val

theorem measurableSet_CondE {x : Ω → AnnularCut} {f : Ω → Maps} {κ : Ω → Code} (hx : Measurable x)
    (hf : Measurable f) (hκ : Measurable κ) : MeasurableSet {ω | CondE (x ω) (f ω) (κ ω)} := by
  have := maps_standard
  have := code_standard
  have hstub : Measurable fun ω => (x ω).stub := measurable_gc.comp hx
  have hs : Measurable fun ω => (x ω).modulus := measurable_gs.comp hx
  have hd : Measurable fun ω => (x ω).driver := measurable_driver.comp hx
  have hfo : Measurable fun ω => (x ω).force := measurable_force.comp hx
  have hst : Measurable fun ω => (x ω).stub.start := measurable_run hstub measurable_const
  have hfin : Measurable fun ω => (x ω).stub.finish := measurable_run hstub measurable_const
  have h1 : MeasurableSet {ω | (x ω).stub.start = pt 0} :=
    measurableSet_eq_fun hst measurable_const
  have h2 : MeasurableSet {ω | ∃ n : ℕ, ∀ i : ℕ,
      1 / ((n : ℝ) + 1) ≤ infDist ((ga (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace ∧
      1 / ((n : ℝ) + 1) ≤ infDist ((gb (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace} := by
    have e : ∀ (g : AnnularCut → Curve), Measurable g → ∀ i : ℕ, Measurable fun ω =>
        infDist ((g (x ω)).run (denseSeq unitInterval i)) (x ω).stub.trace := fun g hg i =>
      measurable_dist_trace hstub (measurable_run (hg.comp hx) measurable_const)
    refine measurableSet_setOf.2 (Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.and ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e ga measurable_ga i))
    · exact measurableSet_setOf.1 (measurableSet_le measurable_const (e gb measurable_gb i))
  have h3 : MeasurableSet {ω | UCk (κ ω) (x ω).modulus} := by
    have hk : ∀ a : ℕ, Measurable fun ω => κ ω (denseSeq Dom a) := fun a =>
      (ContinuousEvalConst.continuous_eval_const _).measurable.comp hκ
    have hu : ∀ a : ℕ, Measurable fun ω => unplace (x ω).modulus (denseSeq Dom a) := by
      intro a
      have h : Continuous fun s : ℝ => unplace s (denseSeq Dom a) := by
        unfold unplace
        fun_prop
      exact h.measurable.comp hs
    refine measurableSet_setOf.2 (Measurable.forall fun n => Measurable.exists fun i =>
      Measurable.forall fun a => Measurable.forall fun b => Measurable.imp ?_ ?_)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hu a).sub (hu b)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hk a).sub (hk b)).norm measurable_const)
  have h4 : MeasurableSet {ω | Tendsto (fun n => f ω (clamp (kfun (κ ω) (x ω).modulus
      (tipSeq (x ω).modulus (x ω).driver n)))) atTop (𝓝 (x ω).stub.finish)} := by
    have : CompleteSpace Sph := complete_of_compact
    refine measurableSet_tendsto_fun (fun n => measurable_fclamp hf (measurable_kfun hκ hs ?_)) hfin
    exact (measurable_tipSeq n).comp (hs.prodMk hd)
  have h5 : MeasurableSet {ω | (x ω).force - (x ω).driver ∈ Icc 0 fullTurn} :=
    (hfo.sub hd) measurableSet_Icc
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

theorem measurableSet_CondG {I J : Ω → AnnularCut} {A : Ω → Curve} {t0 T : Ω → ℝ}
    {G : Ω → RawCurve} {fI : Ω → Maps} {κI : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (ht0 : Measurable t0) (hT : Measurable T) (hG : Measurable G)
    (hf : Measurable fI) (hκ : Measurable κI) :
    MeasurableSet {ω | CondG (I ω) (A ω) (J ω) (t0 ω) (T ω) (G ω) (fI ω) (κI ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hIs : Measurable fun ω => (I ω).stub := measurable_gc.comp hI
  have hJs : Measurable fun ω => (J ω).stub := measurable_gc.comp hJ
  have hs : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have h1 : MeasurableSet {ω | t0 ω ∈ Icc (0 : ℝ) 1} := ht0 measurableSet_Icc
  have h2 : MeasurableSet {ω | (J ω).stub.part 0 (t0 ω) = (I ω).stub} :=
    measurableSet_eq_fun (IGBlueprint.Lib.CurveMeas.measurable_part.comp
      (hJs.prodMk (measurable_const.prodMk ht0))) hIs
  have h3 : MeasurableSet {ω | (I ω).stub ≠ (J ω).stub} := (measurableSet_eq_fun hIs hJs).compl
  have h4 : MeasurableSet {ω | T ω ∈ Ioo (0 : ℝ) 1} := hT measurableSet_Ioo
  have h5 : MeasurableSet {ω | ∀ n : ℕ, Tendsto (fun m => logCode (fI ω) (κI ω) (I ω).modulus
      (shiftIn (I ω).modulus (value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ)))) m)) atTop
      (𝓝 (G ω (denseSeq unitInterval n)))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun n => measurableSet_setOf.1 ?_)
    have hw : Measurable fun ω => value ((A ω).run (T ω * (denseSeq unitInterval n : ℝ))) :=
      measurable_value.comp (measurable_run hA (hT.mul_const _))
    refine measurableSet_tendsto_fun (fun m => measurable_logCode hf hκ hs ?_)
      ((ContinuousEvalConst.continuous_eval_const _).measurable.comp hG)
    exact hw.add (Complex.measurable_ofReal.comp
      ((hs.sub (Complex.measurable_re.comp hw)).div_const _))
  have h6 : MeasurableSet {ω | (J ω).stub = (I ω).stub.join (Curve.ofRaw (G ω))} :=
    measurableSet_eq_fun hJs (IGBlueprint.Lib.CurveMeas.measurable_join.comp
      (hIs.prodMk (IGBlueprint.Lib.CurveBorel.continuous_ofRaw.measurable.comp hG)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

theorem measurableSet_Near {s : Ω → ℝ} {Φ : Ω → PhiC} {c g : Ω → ℂ} (hs : Measurable s)
    (hΦ : Measurable Φ) (hc : Measurable c) (hg : Measurable g) :
    MeasurableSet {ω | Near (s ω) (Φ ω) (c ω) (g ω)} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  refine measurableSet_setOf.2 (Measurable.forall fun m => Measurable.exists fun n =>
    Measurable.forall fun i => Measurable.imp ?_ ?_)
  · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub hc).norm measurable_const)
  · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub hg).norm measurable_const)

theorem measurable_segd {a b : Ω → ℝ} {w : Ω → ℂ} (ha : Measurable a) (hb : Measurable b)
    (hw : Measurable w) : Measurable fun ω => segd (a ω) (b ω) (w ω) := by
  have h : Continuous fun p : ℝ × ℝ × ℂ => segd p.1 p.2.1 p.2.2 := by
    unfold segd
    fun_prop
  exact h.measurable.comp (ha.prodMk (hb.prodMk hw))

theorem measurableSet_Seg {s a b : Ω → ℝ} {Φ : Ω → PhiC} {c c' : Ω → unitInterval → Sph}
    (hs : Measurable s) (ha : Measurable a) (hb : Measurable b) (hΦ : Measurable Φ)
    (hc : ∀ t, Measurable fun ω => c ω t) (hc' : ∀ t, Measurable fun ω => c' ω t)
    (hcc : ∀ ω, Continuous (c ω)) (hcc' : ∀ ω, Continuous (c' ω)) :
    MeasurableSet {ω | SegU (s ω) (a ω) (b ω) (Φ ω) ∧
      SegV (s ω) (a ω) (b ω) (Φ ω) (dTwo (c ω) (c' ω))} := by
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (s ω) p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hs
  have hsd : ∀ p : Dom2, Measurable fun ω => segd (a ω) (b ω) (wOf (s ω) p) := fun p =>
    measurable_segd ha hb (hw p)
  have hdist : ∀ (c : Ω → unitInterval → Sph), (∀ t, Measurable fun ω => c ω t) →
      (∀ ω, Continuous (c ω)) → ∀ p : Dom2,
      Measurable fun ω => infDist (pt (Φ ω p)) (range (c ω)) := by
    intro c hc hcc p
    have e : (fun ω => infDist (pt (Φ ω p)) (range (c ω))) =
        fun ω => ⨅ n : ℕ, dist (pt (Φ ω p)) (c ω (denseSeq unitInterval n)) := by
      funext ω
      exact infDist_range_eq (hcc ω) _
    rw [e]
    exact Measurable.iInf fun n => (continuous_pt.measurable.comp (hv p)).dist (hc _)
  refine measurableSet_setOf.2 (Measurable.and ?_ ?_)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.forall fun j => Measurable.imp ?_ (Measurable.imp ?_ (Measurable.imp ?_ ?_))
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_lt ((hw _).sub (hw _)).norm measurable_const)
    · exact measurableSet_setOf.1 (measurableSet_le ((hv _).sub (hv _)).norm measurable_const)
  · refine Measurable.forall fun m => Measurable.exists fun n => Measurable.forall fun i =>
      Measurable.imp ?_ ?_
    · exact measurableSet_setOf.1 (measurableSet_lt (hsd _) measurable_const)
    · exact measurableSet_setOf.1
        (measurableSet_le ((hdist c hc hcc _).min (hdist c' hc' hcc' _)) measurable_const)

theorem measurableSet_CondP {I J : Ω → AnnularCut} {A : Ω → Curve} {T : Ω → ℝ} {Φ : Ω → PhiC}
    {fI fJ : Ω → Maps} {κI κJ : Ω → Code} (hI : Measurable I) (hA : Measurable A)
    (hJ : Measurable J) (hT : Measurable T) (hΦ : Measurable Φ) (hfI : Measurable fI)
    (hκI : Measurable κI) (hfJ : Measurable fJ) (hκJ : Measurable κJ) :
    MeasurableSet {ω | CondP (I ω) (A ω) (J ω) (T ω) (Φ ω) (fI ω) (κI ω) (fJ ω) (κJ ω)} := by
  have : CompleteSpace Sph := complete_of_compact
  have hsI : Measurable fun ω => (I ω).modulus := measurable_gs.comp hI
  have hsJ : Measurable fun ω => (J ω).modulus := measurable_gs.comp hJ
  have hdI : Measurable fun ω => (I ω).driver := measurable_driver.comp hI
  have hfoI : Measurable fun ω => (I ω).force := measurable_force.comp hI
  have hdJ : Measurable fun ω => (J ω).driver := measurable_driver.comp hJ
  have hfoJ : Measurable fun ω => (J ω).force := measurable_force.comp hJ
  have hv : ∀ p : Dom2, Measurable fun ω => Φ ω p := fun p =>
    (ContinuousEvalConst.continuous_eval_const p).measurable.comp hΦ
  have h1 : MeasurableSet {ω | ∀ k : ℕ, ∃ n : ℕ, ∀ i : ℕ, denseSeq Dom2 i ∈ box k →
      (Φ ω (denseSeq Dom2 i)).re ∈
        Icc ((I ω).modulus / (n + 2)) ((I ω).modulus - (I ω).modulus / (n + 2))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun k => Measurable.exists fun n =>
      Measurable.forall fun i => Measurable.imp measurable_const (Measurable.and ?_ ?_))
    · exact measurableSet_setOf.1
        (measurableSet_le (hsI.div_const _) (Complex.measurable_re.comp (hv _)))
    · exact measurableSet_setOf.1
        (measurableSet_le (Complex.measurable_re.comp (hv _)) (hsI.sub (hsI.div_const _)))
  have hw : ∀ p : Dom2, Measurable fun ω => wOf (J ω).modulus p := by
    intro p
    have h : Continuous fun s : ℝ => wOf s p := by
      unfold wOf
      fun_prop
    exact h.measurable.comp hsJ
  have h2 : MeasurableSet {ω | ∀ i : ℕ, logCode (fI ω) (κI ω) (I ω).modulus (Φ ω (denseSeq Dom2 i)) =
      logCode (fJ ω) (κJ ω) (J ω).modulus (wOf (J ω).modulus (denseSeq Dom2 i))} := by
    refine measurableSet_setOf.2 (Measurable.forall fun i => measurableSet_setOf.1 ?_)
    exact measurableSet_eq_fun (measurable_logCode hfI hκI hsI (hv _))
      (measurable_logCode hfJ hκJ hsJ (hw _))
  have h3 := measurableSet_Near (c := fun ω => ((J ω).modulus : ℂ))
    (g := fun ω => ((I ω).modulus : ℂ)) hsJ hΦ (Complex.measurable_ofReal.comp hsJ)
    (Complex.measurable_ofReal.comp hsI)
  have h4 := measurableSet_Near (c := fun ω => ((J ω).driver : ℂ) * Complex.I)
    (g := fun ω => value ((A ω).run (T ω))) hsJ hΦ
    ((Complex.measurable_ofReal.comp hdJ).mul_const _)
    (measurable_value.comp (measurable_run hA hT))
  have hside : ∀ (e : Ω → ℝ), Measurable e → ∀ t : unitInterval, Measurable fun ω =>
      pt ((((I ω).force + (t : ℝ) * (e ω - (I ω).force) : ℝ) : ℂ) * Complex.I) := by
    intro e he t
    refine continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact hfoI.add ((he.sub hfoI).const_mul _)
  have h5 := measurableSet_Seg (c := fun ω => side1 (I ω)) (c' := fun ω => side2 (A ω) (T ω))
    hsJ hdJ hfoJ hΦ (hside _ hdI) (fun t => measurable_run hA (hT.mul_const _))
    (fun ω => continuous_side1 _) (fun ω => continuous_side2 _ _)
  have h6 := measurableSet_Seg (c := fun ω => side3 (I ω)) (c' := fun ω => side4 (A ω) (T ω))
    (b := fun ω => (J ω).driver + fullTurn) hsJ hfoJ (hdJ.add_const _) hΦ
    (hside _ (hdI.add_const _))
    (fun t => continuous_deck1.measurable.comp (measurable_run hA (hT.mul_const _)))
    (fun ω => continuous_side3 _) (fun ω => continuous_side4 _ _)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

end IGBlueprint.Piece
end Piece


section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Ring IGBlueprint.Lib.N79_1Edge
  IGBlueprint.Piece.GACross IGBlueprint.Piece.GADisk IGBlueprint.Piece.GARing
attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric
  IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### The data of the witness and the conditions on them -/

noncomputable def QCond {Yr : Type} (Qr : Set (AnnularCut × Yr)) (I J : AnnularCut) (s : ℝ) (A : Curve) (yR : Yr)
    (t0 T : ℝ) (G : RawCurve) (Φ : PhiC) (fI : Maps) (κI : Code) (fJ : Maps) (κJ : Code) : Prop :=
  J.outer = I.outer ∧ J.modulus = s ∧ I.time < J.time ∧ (J, yR) ∈ Qr ∧
  (I, fI, κI) ∈ Gr ∧ (J, fJ, κJ) ∈ Gr ∧ CondE J fJ κJ ∧ CondG I A J t0 T G fI κI ∧
  CondP I A J T Φ fI κI fJ κJ

abbrev Wit (Yr : Type) := Yr × ℝ × ℝ × RawCurve × PhiC × (Maps × Code) × (Maps × Code)

noncomputable def QSet {Yr : Type} (Qr : Set (AnnularCut × Yr)) :
    Set ((((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr) :=
  {p | QCond Qr p.1.1.1.1 p.1.2 p.1.1.1.2 p.1.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1
    p.2.2.2.2.2.1 p.2.2.2.2.2.2.1.1 p.2.2.2.2.2.2.1.2 p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2}

theorem measurableSet_QSet {Yr : Type} [MeasurableSpace Yr] {Qr : Set (AnnularCut × Yr)}
    (hQr : MeasurableSet Qr) : MeasurableSet (QSet Qr) := by
  have := maps_standard
  have := code_standard
  have mI : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.1 :=
    measurable_fst.fst.fst.fst
  have ms : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.1.2 :=
    measurable_fst.fst.fst.snd
  have mA : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.1.2 :=
    measurable_fst.fst.snd
  have mJ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.1.2 :=
    measurable_fst.snd
  have myR : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.1 :=
    measurable_snd.fst
  have mt0 : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.1 :=
    measurable_snd.snd.fst
  have mT : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.1 :=
    measurable_snd.snd.snd.fst
  have mG : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr => p.2.2.2.2.1 :=
    measurable_snd.snd.snd.snd.fst
  have mΦ : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.1 := measurable_snd.snd.snd.snd.snd.fst
  have mfg : Measurable fun p : (((AnnularCut × ℝ) × Curve) × AnnularCut) × Wit Yr =>
      p.2.2.2.2.2.2 := measurable_snd.snd.snd.snd.snd.snd
  have mfI := mfg.fst.fst
  have mκI := mfg.fst.snd
  have mfJ := mfg.snd.fst
  have mκJ := mfg.snd.snd
  have h1 := measurableSet_eq_fun (measurable_outer.comp mJ) (measurable_outer.comp mI)
  have h2 := measurableSet_eq_fun (measurable_gs.comp mJ) ms
  have h3 := measurableSet_lt (measurable_time.comp mI) (measurable_time.comp mJ)
  have h4 := (mJ.prodMk myR) hQr
  have h5 := (mI.prodMk (mfI.prodMk mκI)) measurableSet_Gr
  have h6 := (mJ.prodMk (mfJ.prodMk mκJ)) measurableSet_Gr
  have h7 := measurableSet_CondE mJ mfJ mκJ
  have h8 := measurableSet_CondG mI mA mJ mt0 mT mG mfI mκI
  have h9 := measurableSet_CondP mI mA mJ mT mΦ mfI mκI mfJ mκJ
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter h9)))))))

/-! ### Facts on a marked cut and a line -/

theorem continuousAt_value (z : ℂ) : ContinuousAt value (pt z) := by
  rw [pt, OnePoint.continuousAt_coe]
  exact continuousAt_id

theorem logPoint_strip {I : AnnularCut} {f : Maps} {κ : Code}
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (hw : w ∈ strip I.modulus) : I.logPoint w = logCode f κ I.modulus w :=
  hval _ (exp_mem_ann hw)

theorem logCode_tendsto {I : AnnularCut} {f : Maps} {κ : Code}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))))
    (hval : ∀ z ∈ ann (Real.exp (-I.modulus)), I.map (pt z) = f (clamp (kfun κ I.modulus z)))
    {w : ℂ} (h0 : 0 ≤ w.re) (h1 : w.re < I.modulus) :
    Tendsto (fun m => logCode f κ I.modulus (shiftIn I.modulus w m)) atTop (𝓝 (I.logPoint w)) :=
  ((logPoint_facts I hcont).2 w h0 h1).congr fun m => logPoint_strip hval (shiftIn_mem h0 h1 m)

theorem line_points {I : AnnularCut} {A : Curve} (hs : 0 < I.modulus) (hA : basicLine I A) :
    ∀ q ∈ A.trace, q = pt (value q) ∧ 0 ≤ (value q).re ∧ (value q).re < I.modulus := by
  intro q hq
  rcases hA.2.2.2 hq with h | h
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re ∈ Ioo 0 I.modulus := hz
    exact ⟨rfl, hz'.1.le, hz'.2⟩
  · obtain ⟨z, hz, rfl⟩ := h
    have hz' : z.re = 0 := hz
    have h1 : (value (pt z)).re = 0 := hz'
    exact ⟨rfl, h1.symm ▸ le_rfl, h1.symm ▸ hs⟩

theorem line_log_continuous {I : AnnularCut} {A : Curve}
    (hcont : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus))))) (hs : 0 < I.modulus)
    (hA : basicLine I A) : ContinuousOn (I.logPoint ∘ value) A.trace := by
  refine (logPoint_facts I hcont).1.comp (fun q hq => ?_) fun q hq =>
    ⟨(line_points hs hA q hq).2.1, (line_points hs hA q hq).2.2⟩
  have h := continuousAt_value (value q)
  rw [← (line_points hs hA q hq).1] at h
  exact h.continuousWithinAt

theorem run_mem_trace (A : Curve) {u : ℝ} (hu : u ∈ unitInterval) : A.run u ∈ A.trace :=
  ⟨u, hu, rfl⟩

/-- The raw curve of the image of the line up to the parameter `T`. -/
theorem map_part {A : Curve} {g : Sph → Sph} (hg : ContinuousOn g A.trace) {T : ℝ}
    (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ G : RawCurve, (∀ u : unitInterval, G u = g (A.run (T * u))) ∧
      (A.part 0 T).map g = Curve.ofRaw G := by
  have hmem : ∀ u : unitInterval, T * (u : ℝ) ∈ unitInterval := fun u =>
    ⟨mul_nonneg hT.1.le u.2.1, mul_le_one₀ hT.2.le u.2.1 u.2.2⟩
  set p : RawCurve := IGBlueprint.Lib.CurveMeas.partOf A.rep 0 T with hpdef
  have hp : ∀ u : unitInterval, p u = A.run (T * (u : ℝ)) := by
    intro u
    rw [run_eq]
    show A.rep (IGBlueprint.Lib.CurveMeas.aff 0 T u) = A.rep (projIcc 0 1 _ (T * (u : ℝ)))
    unfold IGBlueprint.Lib.CurveMeas.aff
    rw [zero_add, sub_zero]
  have hpK : ∀ u, p u ∈ A.trace := fun u => by
    rw [hp]
    exact run_mem_trace A (hmem u)
  refine ⟨IGBlueprint.Lib.N17_2Chart.comp g p hg hpK, fun u => ?_, ?_⟩
  · rw [IGBlueprint.Lib.N17_2Chart.comp_apply, hp]
  · rw [IGBlueprint.Lib.CurveMeas.part_eq_partOf]
    exact IGBlueprint.Lib.N17_2Chart.map_ofRaw (isCompact_trace A) hpK hg

theorem finish_part (A : Curve) (a b : ℝ) : (A.part a b).finish = A.run b := by
  have h : ContinuousOn (fun s : ℝ => A.run (a + (b - a) * s)) unitInterval :=
    ((continuous_run A).comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  show (Curve.ofFun fun s => A.run (a + (b - a) * s)).finish = A.run b
  rw [finish_ofFun h]
  congr 1
  ring

theorem eq_of_denseSeq {G G' : RawCurve}
    (h : ∀ n : ℕ, G (denseSeq unitInterval n) = G' (denseSeq unitInterval n)) : G = G' := by
  have h1 : (G : unitInterval → Sph) = G' := by
    refine Continuous.ext_on (denseRange_denseSeq unitInterval) G.continuous G'.continuous ?_
    rintro _ ⟨n, rfl⟩
    exact h n
  exact DFunLike.coe_injective h1

theorem raw_standard : StandardBorelSpace RawCurve := by
  have : CompleteSpace Sph := complete_of_compact
  infer_instance

theorem phi_standard : StandardBorelSpace PhiC := by
  infer_instance

/-! ### The piece -/

theorem growthAnalytic (hR : RayAnalytic) : GrowthAnalytic := by
  obtain ⟨Yr, mYr, sYr, Qr, hQr, hR'⟩ := hR
  have := maps_standard
  have := code_standard
  have : CompleteSpace Sph := complete_of_compact
  have := raw_standard
  have := phi_standard
  refine ⟨Wit Yr, inferInstance, inferInstance, QSet Qr, measurableSet_QSet hQr, ?_⟩
  intro I J s A hI hA
  obtain ⟨fI, κI, hGI, hvalI, -, -, -, -⟩ := ring_forward I hI
  have hsI : 0 < I.modulus := hI.2.2.2.1
  have hcontI : ContinuousOn I.map (closure (pt '' ann (Real.exp (-I.modulus)))) :=
    hI.2.2.2.2.1.2
  have hgc : ContinuousOn (I.logPoint ∘ value) A.trace := line_log_continuous hcontI hsI hA
  have hAstart : A.start = pt ((I.driver : ℂ) * Complex.I) := hA.2.1
  have hlim : ∀ q ∈ A.trace, Tendsto
      (fun m => logCode fI κI I.modulus (shiftIn I.modulus (value q) m)) atTop
      (𝓝 ((I.logPoint ∘ value) q)) := fun q hq =>
    logCode_tendsto hcontI hvalI (line_points hsI hA q hq).2.1 (line_points hsI hA q hq).2.2
  constructor
  · rintro ⟨hout, hJ, hmod, htime, hsp, T, hT, hstub, Φ, hΦc, hΦm, hend, htip, hfirst, hsecond⟩
    obtain ⟨fJ, κJ, hGJ, hvalJ, hucJ, htipJ, hstJ, hdisjJ⟩ := ring_forward J hJ
    have hsJ : 0 < J.modulus := hJ.2.2.2.1
    obtain ⟨yR, hyR⟩ := (hR' J hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
      hJ.2.2.2.2.2.2.1 hJ.2.2.2.2.2.2.2.2).1 hJ.2.2.2.2.2.2.2.1
    obtain ⟨⟨t0, ht0, hpart⟩, hne⟩ := hsp
    obtain ⟨G, hG, hmap⟩ := map_part hgc hT
    set Φc : PhiC := ⟨fun p => Φ (wOf J.modulus p),
      hΦc.comp_continuous (continuous_wOf _) fun p => wOf_mem hsJ p⟩ with hΦcdef
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => rfl
    have hE : CondE J fJ κJ := ⟨hstJ, (disjoint_iff_far J).1 hdisjJ, (uc_iff hsJ).1 hucJ, htipJ,
      hJ.2.2.2.2.2.2.1⟩
    have hCG : CondG I A J t0 T G fI κI := by
      refine ⟨ht0, hpart, hne, hT, fun n => ?_, hstub.trans (congrArg _ hmap)⟩
      rw [hG]
      exact hlim _ (run_mem_trace A ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
        mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩)
    have hCP : CondP I A J T Φc fI κI fJ κJ := by
      refine ⟨(inside_iff hsJ hsI h hΦc).1 fun w hw => (hΦm w hw).1, fun i => ?_,
        (near_iff hsJ h _ _).1 hend, ?_, ?_, ?_⟩
      · have hw := wOf_mem hsJ (denseSeq Dom2 i)
        have h1 := hΦm _ hw
        rw [h, ← logPoint_strip hvalI h1.1, ← logPoint_strip hvalJ hw]
        exact h1.2
      · have h1 := htip
        rw [finish_part] at h1
        exact (near_iff hsJ h _ _).1 h1
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).1
        rw [htr] at hfirst
        exact (seg_iff hsJ (sub_nonneg.1 hJ.2.2.2.2.2.2.1.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hfirst
      · have htr := (piece_traces I A hT.1.le hT.2.le hAstart).2
        rw [htr] at hsecond
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hJ.2.2.2.2.2.2.1.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).1 hsecond
    exact ⟨(yR, t0, T, G, Φc, (fI, κI), (fJ, κJ)),
      ⟨hout, hmod, htime, hyR, hGI, hGJ, hE, hCG, hCP⟩⟩
  · rintro ⟨⟨yR, t0, T, G, Φc, ⟨fI', κI'⟩, ⟨fJ, κJ⟩⟩, hq⟩
    obtain ⟨hout, hmod, htime, hyR, hGI', hGJ, hE, hCG, hCP⟩ :
        QCond Qr I J s A yR t0 T G Φc fI' κI' fJ κJ := hq
    have hfEq : fI' = fI := diskGood_unique hGI'.1 hGI'.2.1 hGI.2.1
    subst hfEq
    have hκEq : κI' = κI := annGood_unique hGI'.2.2 hGI.2.2
    subst hκEq
    obtain ⟨hst, hfar, huck, htipk, hforce⟩ := hE
    obtain ⟨ht0, hpart, hne, hT, hγ, hstub⟩ := hCG
    obtain ⟨hin, heq, hend, htip, hfirst, hsecond⟩ := hCP
    have hsJ : 0 < J.modulus := hGJ.2.2.pos
    have hgood : J.outer.good := hout ▸ hI.1
    obtain ⟨hfill, hfc, hs', hext, hlp, hfit, hvalJ⟩ := ring_marked_pre J fJ κJ hGJ hgood hst
      ((disjoint_iff_far J).2 hfar) ((uc_iff hsJ).2 huck) htipk
    have hray := (hR' J hgood hfill hfc hs' hext hlp hforce hfit).2 ⟨yR, hyR⟩
    have hJ : J.marked := ⟨hgood, hfill, hfc, hs', hext, hlp, hforce, hray, hfit⟩
    obtain ⟨G0, hG0, hmap⟩ := map_part hgc hT
    have hGeq : G = G0 := by
      refine eq_of_denseSeq fun n => ?_
      rw [hG0]
      exact tendsto_nhds_unique (hγ n) (hlim _ (run_mem_trace A
        ⟨mul_nonneg hT.1.le (denseSeq unitInterval n).2.1,
          mul_le_one₀ hT.2.le (denseSeq unitInterval n).2.1 (denseSeq unitInterval n).2.2⟩))
    set Φ : ℂ → ℂ := fun w => Φc (qOf J.modulus w) with hΦdef
    have hΦc : ContinuousOn Φ (strip J.modulus) :=
      Φc.continuous.comp_continuousOn (continuousOn_qOf hsJ)
    have h : ∀ p, Φc p = Φ (wOf J.modulus p) := fun p => by
      show Φc p = Φc (qOf J.modulus (wOf J.modulus p))
      rw [qOf_wOf hsJ]
    have hins : ∀ w ∈ strip J.modulus, Φ w ∈ strip I.modulus :=
      (inside_iff hsJ hsI h hΦc).2 hin
    have hcontJ : ContinuousOn J.map (closure (pt '' ann (Real.exp (-J.modulus)))) := hext.2
    have hsub : ∀ (K : AnnularCut), strip K.modulus ⊆ {w : ℂ | 0 ≤ w.re ∧ w.re < K.modulus} :=
      fun K w hw => ⟨le_of_lt hw.1, hw.2⟩
    have hlog : ∀ w ∈ strip J.modulus, I.logPoint (Φ w) = J.logPoint w := by
      intro w hw
      have c1 : Continuous fun p : Dom2 => I.logPoint (Φc p) := by
        refine ((logPoint_facts I hcontI).1.mono (hsub I)).comp_continuous Φc.continuous fun p => ?_
        rw [h]
        exact hins _ (wOf_mem hsJ p)
      have c2 : Continuous fun p : Dom2 => J.logPoint (wOf J.modulus p) :=
        ((logPoint_facts J hcontJ).1.mono (hsub J)).comp_continuous (continuous_wOf _)
          fun p => wOf_mem hsJ p
      have hall : (univ : Set Dom2) ⊆
          {p | I.logPoint (Φc p) = J.logPoint (wOf J.modulus p)} := by
        refine of_denseSeq isOpen_univ (isClosed_eq c1 c2) fun i _ => ?_
        have h1 : Φc (denseSeq Dom2 i) ∈ strip I.modulus := by
          rw [h]
          exact hins _ (wOf_mem hsJ _)
        show I.logPoint (Φc (denseSeq Dom2 i)) = J.logPoint (wOf J.modulus (denseSeq Dom2 i))
        rw [logPoint_strip hvalI h1, logPoint_strip hvalJ (wOf_mem hsJ _)]
        exact heq i
      have h2 : I.logPoint (Φc (qOf J.modulus w)) = J.logPoint (wOf J.modulus (qOf J.modulus w)) :=
        hall (mem_univ _)
      rwa [wOf_qOf hsJ hw] at h2
    have hgrown : I.grownAlong (A.part 0 T) J := by
      refine ⟨Φ, hΦc, fun w hw => ⟨hins w hw, hlog w hw⟩, (near_iff hsJ h _ _).2 hend, ?_, ?_, ?_⟩
      · rw [finish_part]
        exact (near_iff hsJ h _ _).2 htip
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).1]
        exact (seg_iff hsJ (sub_nonneg.1 hforce.1) h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side1 I) (continuous_side2 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hfirst
      · rw [(piece_traces I A hT.1.le hT.2.le hAstart).2]
        have hab : J.force ≤ J.driver + fullTurn := by
          have := hforce.2
          linarith
        exact (seg_iff hsJ hab h hΦc (dTwo_continuous _ _)
          (dTwo_zero (continuous_side3 I) (continuous_side4 A T)) (dTwo_le _ _)
          (dTwo_nonneg _ _)).2 hsecond
    refine ⟨hout, hJ, hmod, htime, ⟨⟨t0, ht0, hpart⟩, hne⟩, T, hT, ?_, hgrown⟩
    rw [hstub, hGeq, ← hmap]

end IGBlueprint.Piece
end Piece

end Part_GrowthAnalytic

theorem IGBlueprint.CutRoute.cutStop (p : PairParameters) (hp : p.good) : IGBlueprint.CutRoute.CutStop p := by
  have hGA : IGBlueprint.CutRoute.GrowthAnalytic := IGBlueprint.Piece.growthAnalytic IGBlueprint.PieceRay.rayAnalytic
  exact IGBlueprint.CutRoute.cutStop_of_ref_reach p hp
    (fun I hI hs ht => IGBlueprint.QLines.ref_ordered p I hp hI hs ht)
    (fun I hI hs ht x hx => IGBlueprint.QLines.ref_line p I hp hI hs ht x hx)
    (fun I hI hs => IGBlueprint.CutRoute.reachAll_marked I hI hs) hGA

#print axioms IGBlueprint.CutRoute.cutStop
