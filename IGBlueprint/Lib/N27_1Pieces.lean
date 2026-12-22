import IGBlueprint.Lib.N27_1Interfaces
import IGBlueprint.Lib.N25_6MaxCutTests
import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N27_1_LabelRegular
import IGBlueprint.Lib.N27_1_StageOrder

/-! # Definitions for the pieces of node 27.1

The predicates used by the pieces of items 7, 8, 12 and 13. The pieces themselves are theorems about them. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace Items

section
def ExitReg (U : Window) (b : PlaneRay) (T : ℝ) :=
  b.admissibleTo T ∧ IsCompact (b.trace T) ∧ b.trace T ⊆ points U ∧
  ContinuousOn b.tipLog (Iic T) ∧ InjOn b.tipLog (Iic T) ∧
  (∀ t ≤ T, Complex.exp (b.tipLog t) = b.η t) ∧
  Tendsto (Complex.re ∘ b.tipLog) atBot atBot ∧
  liftedSecants (Iic T) b.tipLog (logSecants (Iic T) b.tipLog) ∧
  (∀ t ≤ T, ∀ᶠ v in atBot, logSecants (Iic T) b.tipLog v t = (b.tipLog t - b.tipLog v).arg) ∧
  ∀ q : ℚ, (q:ℝ) ≤ T → b.X q ∈ Ioo 0 fullTurn
def CleanSlit (b : PlaneRay) (T s d q : ℝ) :=
  d < s ∧ s < q ∧ q < T ∧ InjOn b.η (Icc d q) ∧
  Disjoint (b.η '' Ioc d q) (b.trace d) ∧
  Disjoint (b.η '' Ico d q) (b.η '' Ioc q T) ∧
  (∀ t ∈ Ioc d q, b.η t ∈ b.exterior d) ∧
  b.X d ∈ Ioo 0 fullTurn ∧ b.X q ∈ Ioo 0 fullTurn
def inSector (b : PlaneRay) (q : ℝ) (e : Side) (a : ℝ) :=
  e.select (a + b.U q ∈ Ioo (-(b.X q)) 0)
           (a + b.U q ∈ Ioo 0 (fullTurn - b.X q))
def EdgeAt (b : PlaneRay) (q : ℝ) (e : Side) (a t : ℝ) :=
  inSector b q e a ∧ b.inv q (cpt a) = pt (b.η t)
variable {U : Window} {b : PlaneRay} {T s d q : ℝ}
def Flank (b : PlaneRay) (q s d : ℝ) (e : Side) (a : ℝ) (p : ℝ → ℝ) :=
  let J := uIcc (-b.U q) a
  ContinuousOn p J ∧ p (-b.U q) = q ∧ p a < s ∧ d < p a ∧
  (∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y)) ∧
  (∀ x ∈ J, x ≠ -b.U q → EdgeAt b q e x (p x))
def FaceData (U : Window) (b : PlaneRay) (T s q : ℝ) (e : Side)
    (c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ) :=
  0 < r ∧ r < 1 ∧
  EqOn g (shore b q c) (halfDisk r) ∧
  ContinuousOn g (closure (halfDisk r)) ∧ InjOn g (closure (halfDisk r)) ∧
  MapsTo g (closure (halfDisk r)) (points U) ∧
  MapsTo g (halfDisk r) (points U \ b.trace T) ∧
  s ∈ p '' Ioo (-(r:ℝ)) r ∧
  MapsTo p (Ioo (-(r:ℝ)) r) (Iio q) ∧
  ContinuousOn p (Ioo (-(r:ℝ)) r) ∧
  (∀ x ∈ Ioo (-(r:ℝ)) r, g x = b.η (p x) ∧ EdgeAt b q e (c+x) (p x)) ∧
  ∀ x ∈ Ioo (-(r:ℝ)) r, ∀ y ∈ Ioo (-(r:ℝ)) r, p x < p y ↔ 0 < e.sign * (x-y)
open N4_2
def rightHP := {w : ℂ | 0 < w.re}
def diskLogPt (b : PlaneRay) (q : ℝ) (w : ℂ) :=
  localCoord (b.inv q) (Complex.exp (-(b.U q : ℂ)*Complex.I-w))
def qLog (b : PlaneRay) (q : ℝ) :=
  b.extLog q (fun z => z * b.jCoord q z / Real.exp q)
def lLog (b : PlaneRay) (q : ℝ) :=
  b.extLog q (fun z => -z^2 * deriv (b.jCoord q) z / Real.exp q)
def alpha (b : PlaneRay) (q : ℝ) (w : ℂ) :=
  (qLog b q (diskLogPt b q w) - lLog b q (diskLogPt b q w)).im
def edgeW (b : PlaneRay) (q a : ℝ) : ℂ := -Complex.I * ((a+b.U q : ℝ) : ℂ)
def LogExterior (b : PlaneRay) (q : ℝ) (ψ : ℂ → ℂ) :=
  DifferentiableOn ℂ ψ rightHP ∧ InjOn ψ rightHP ∧
  (∀ w ∈ rightHP, ψ w = (q:ℂ) + w + b.U q * Complex.I + qLog b q (diskLogPt b q w)) ∧
  (∀ w ∈ rightHP, Complex.exp (ψ w) = diskLogPt b q w ∧
    diskLogPt b q w ∈ b.exterior q ∧
    deriv ψ w = Complex.exp (qLog b q (diskLogPt b q w) - lLog b q (diskLogPt b q w))) ∧
  (∀ w : ℂ, diskLogPt b q w ≠ 0 → w.re = 0 →
     ContinuousWithinAt ψ (insert w rightHP) w ∧ Complex.exp (ψ w) = diskLogPt b q w) ∧
  ψ 0 = b.tipLog q
def NormPairs (ψ : ℂ → ℂ) (α : ℂ → ℝ) (A : ℂ × ℂ → ℝ) :=
  ContinuousOn A (rightHP ×ˢ rightHP) ∧
  (∀ z ∈ rightHP, ∀ w ∈ rightHP, ArgOf (A (z,w)) (dd ψ z w)) ∧
  ∀ z ∈ rightHP, A (z,z) = α z
def EdgeLift (ψ : ℂ → ℂ) (A : ℂ × ℂ → ℝ) (u : ℂ) :=
  ContinuousOn (fun w => A (u,w)) rightHP ∧
  ∀ w ∈ rightHP, Tendsto (fun z => A (z,w)) (𝓝[rightHP] u) (𝓝 (A (u,w)))
def bankF (b : PlaneRay) (q : ℝ) (c : ℚ) (g : ℂ → ℂ) (z : ℂ) :=
  exteriorPhase b q (g z) - ((c:ℝ) + z.re) + π/2
def faceW (b : PlaneRay) (q : ℝ) (c : ℚ) (z : ℂ) :=
  -Complex.I * ((c:ℂ) + z + b.U q)
def bankL (b : PlaneRay) (q : ℝ) (c : ℚ) (ψ : ℂ → ℂ)
    (A : ℂ × ℂ → ℝ) (z w : ℂ) :=
  let u := faceW b q c z
  let v := faceW b q c w
  A (u,v) - π/2 + expTurn (ψ u) (ψ v)
def SmallFace (U : Window) (b : PlaneRay) (T s q : ℝ) (e : Side)
    (c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ) (ψ : ℂ → ℂ) :=
  FaceData U b T s q e c r g p ∧
  ContinuousOn (ψ ∘ faceW b q c) (closure (halfDisk r)) ∧
  (∀ z ∈ closure (halfDisk r), Complex.exp (ψ (faceW b q c z)) = g z ∧
    |(ψ (faceW b q c z)).im - (b.tipLog s).im| < π/3) ∧
  ∀ x ∈ Ioo (-(r:ℝ)) r, ψ (faceW b q c x) = b.tipLog (p x)
variable {e : Side} {c r : ℚ} {g ψ : ℂ → ℂ} {p : ℝ → ℝ} {k : ℝ}
def Attached (b : PlaneRay) (q : ℝ) (ψ : ℂ → ℂ) (A : ℂ × ℂ → ℝ) :=
  NormPairs ψ (alpha b q) A ∧
  ∀ u : ℂ, u.re = 0 → diskLogPt b q u ≠ 0 →
    EdgeLift ψ A u ∧
    ∀ v : ℂ, v.re = 0 → diskLogPt b q v ≠ 0 → ψ u ≠ ψ v →
      Tendsto (fun z : ℂ × ℂ => A z) (𝓝[rightHP ×ˢ rightHP] (u,v)) (𝓝 (A (u,v))) ∧
      Tendsto (fun z => A (u,z)) (𝓝[rightHP] v) (𝓝 (A (u,v)))
variable {A : ℂ × ℂ → ℝ}
end
section
section
variable {U V : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {τ t : PlaneRay → ℝ} {M M₁ : ExitPair U → Fld U}
def cutG {U : Window} (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  readSigma J (oldObs τ)
def onPatch {U : Window} (J : Measure (ExitPair U)) (E : Set (ExitPair U)) :=
  (J E)⁻¹ • J.restrict E
def CutMean (k : ℝ) {U : Window} (m : ℂ → ℝ) (J : Measure (ExitPair U))
    (τ : PlaneRay → ℝ) (M : ExitPair U → Fld U) :=
  Recorded J (cutG J τ) M ∧
  (∀ᵐ x ∂J, actualMean k m τ x (M x)) ∧
  AEMeasurable (oldObs τ) J ∧ SigmaFinite (J.map (oldObs τ)) ∧
  (∀ᵐ x ∂J, ExitReg U x.1 (τ x.1)) ∧
  ∀ E : Set (ExitPair U), MeasurableSet[cutG J τ] E → 0 < J E → J E < ⊤ →
    SplitMean (Background.proper U m) (onPatch J E) (cutG J τ)
      Prod.snd (remWin τ) M
def seenShore {U : Window} (t : PlaneRay → ℝ) (c : ℚ) (x : ExitPair U) :=
  shore x.1 (t x.1) c
def roomShore (U : Window) (r : ℝ) (f : ℂ → ℂ) :=
  closure (f '' halfDisk r) ⊆ points U ∧ IsCompact (closure (f '' halfDisk r))
def PatchOdd {U : Window} (τ t : PlaneRay → ℝ)
    (M M₁ : ExitPair U → Fld U) (c r : ℚ) (x : ExitPair U) :=
  let f := seenShore t c x
  MapsTo f (halfDisk r) (points (remWin τ x)) →
    ∀ u ∈ Ioo (0:ℝ) r, oddAcross u (hvalue (M x - M₁ x) ∘ f)
end

end
section
section
variable {k : ℝ} {U V : Window} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
  {τ : PlaneRay → ℝ}
def BankValues (k : ℝ) (U : Window) (y : ℝ × PlaneRay) (u : ℂ → ℝ) :=
  let a := oldLine y.2 y.1
  ∀ s : ℝ, s < y.1 → a.isolatedIn (Iic y.1) s → a.pos s ≠ 0 →
    ∀ e : Side, ∃ (r : ℝ) (g : ℂ → ℂ) (p : ℝ → ℝ)
      (L : ℂ → ℂ → ℝ) (F : ℂ → ℝ),
      0 < r ∧ DifferentiableOn ℂ g (halfDisk r) ∧
      MapsTo g (closure (halfDisk r)) (points U) ∧
      MapsTo g (halfDisk r) (points (cutResidual U y)) ∧
      s ∈ p '' Ioo (-r) r ∧ MapsTo p (Ioo (-r) r) (Iio y.1) ∧
      oldRead a u F g p L k r e
def ReadsFinal (k : ℝ) (U : Window) (y : ℝ × PlaneRay) (M : Fld U) :=
  ExitReg U y.2 y.1 ∧ Greenian (cutResidual U y) ∧
  Harmonic (points (cutResidual U y)) (hvalue M) ∧
  Represents M (points (cutResidual U y)) (hvalue M) ∧
  BankValues k U y (hvalue M)
def Picture (k : ℝ) (U : Window) (y : ℝ × PlaneRay) (Q : Measure (Fld U)) :=
  ∃ M : Fld U, ReadsFinal k U y M ∧
    Q.map (restrictField (cutResidual U y)) =
      gffLaw (cutResidual U y) (hvalue M)
def PictureLaw (k : ℝ) (U : Window) (J : Measure (ExitPair U)) (τ : PlaneRay → ℝ) :=
  SigmaFinite (J.map (oldObs τ)) ∧
  ∃ K : Kernel (ℝ × PlaneRay) (Fld U), IsMarkovKernel K ∧
    Given J (oldObs τ) Prod.snd K ∧
    ∀ᵐ y ∂J.map (oldObs τ), Picture k U y (K y)
end

section
variable {Ω : Type} [MeasurableSpace Ω] {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}
def ctr (d : Exp Ω) := around d.b.U (d.z 0)
def centred (d : Exp Ω) (k : ℝ) (h : Fld d.b.U) : Fld (ctr d) :=
  moveField (ctr d) (d.z 0) (d.θ * (Seed.flow k 0 0).σ) h
def orbitStage (d : Exp Ω) (n : ℕ) (l : ℤ) (x : Ω) :=
  (d.γ x 0 n).addIndex (if ctr d = ⊤ then l else 0)
def DominatesStage (d : Exp Ω) (k : ℝ) (n : ℕ) (J : Measure (ExitPair (ctr d))) :=
  d.P.map (fun x => (d.γ x 0 n, centred d k (d.h x))) ≪ J ∧
  J.map Prod.fst ≪ Measure.sum (fun l : ℤ => d.P.map (orbitStage d n l))
def StageSource (d : Exp Ω) (k : ℝ) (n : ℕ) (J : Measure (ExitPair (ctr d))) :=
  DominatesStage d k n J ∧
  ∀ τ, exitStop (exhauster (ctr d) n) J τ → PictureLaw k (ctr d) J τ
def strictAt (d : Exp Ω) (n : ℕ) (x : Ω) :=
  d.T x < Ray.endTime (ctr d) (d.γ x 0) n
def restored (n : ℕ) (r : Rc) : ℝ × PlaneRay :=
  (r.1.1, (r.1.2 n).addIndex r.2.1)
def FieldSlice (d : Exp Ω) (k : ℝ) (p : d.Plan) (n : ℕ) (r : Rc) :=
  ∃ Q : Measure (Fld (ctr d)), Picture k (ctr d) (restored n r) Q ∧
    (p.R r).map (centred d k ∘ Prod.fst) ≪ Q
def located (d : Exp Ω) (r : Rc) (y : ℝ × PlaneRay) :=
  let a := oldLine y.2 y.1
  let s := r.2.2.1
  s < y.1 ∧ a.isolatedIn (Iic y.1) s ∧ a.pos s ≠ 0 ∧
    a.approaching s d.e (fun i => d.z (r.2.2.2 i) - d.z 0)
def follows (d : Exp Ω) (k : ℝ) (y : ℝ × PlaneRay) (v : Ray) :=
  let a := Passage.ray d.b.U (d.z 0) v k d.θ
  let b := oldLine y.2 y.1
  y.1 ∈ a.I ∧ Iic y.1 ⊆ a.I ∧
  (∀ t ≤ y.1, a.pos t = b.pos t + d.z 0) ∧
  ∀ u v : ℝ, u < v → v ≤ y.1 → a.arg u v = b.arg u v
def chartOf (d : Exp Ω) (c : Frame d.b) (w : ℂ) := c.F w - d.z 0
def Mouth (d : Exp Ω) (k : ℝ) (r : Rc) (y : ℝ × PlaneRay)
    (u : ℂ → ℝ) (c : Frame d.b) (t : ℝ → ℝ) (f : Flattening) :=
  let a := oldLine y.2 y.1
  let g := chartOf d c
  let R := 3*c.ρ
  0 < c.ρ ∧ DifferentiableOn ℂ g (halfDisk R) ∧
  MapsTo g (closure (halfDisk R)) (points (ctr d)) ∧
  MapsTo g (halfDisk R) (points (cutResidual (ctr d) y)) ∧
  oldRead a u c.a g t c.L k R d.e ∧ t 0 = r.2.2.1 ∧
  (∀ x ∈ Ioo (-R) R, t x < y.1 ∧ a.isolatedIn (Iic y.1) (t x) ∧
    ∃ f' : Flattening, f'.straight a (t x) ∧ ∀ z, (f'.F z).im = (f.F z).im) ∧
  (∀ w ∈ halfDisk R, d.e.sign * (f.F (g w)).im < 0) ∧
  Tendsto c.xs atTop (𝓝 0) ∧ Tendsto c.ys atTop (𝓝 0) ∧
  ∀ᶠ i in atTop, c.cap i Complex.I = d.z (r.2.2.2 i)
def chartCorridor (d : Exp Ω) (c : Frame d.b) : Corridor :=
  ⟨win (halfDisk (2*c.ρ)), win (halfDisk (3*c.ρ/2)), 0, c.ρ/2, chartOf d c, c.a⟩
def FlatCorridor (d : Exp Ω) (k : ℝ) (y : ℝ × PlaneRay)
    (u : ℂ → ℝ) (c : Frame d.b) :=
  let C := chartCorridor d c
  C.fits (cutResidual (ctr d) y) ∧
  ∀ x ∈ C.contacts, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (x-δ) (x+δ),
    Tendsto (fun z => u (C.f z) - chi k * C.a z)
      (𝓝[IGBlueprint.H] (t:ℂ)) (𝓝 (d.e.sign * lam k))
variable {r : Rc} {y : ℝ × PlaneRay} {M : Fld (ctr d)}
  {c : Frame d.b} {t : ℝ → ℝ} {f : Flattening}
def recolour {b : Background} (c : Frame b) (G : Fld b.U → Fld hWin) :
    Frame b := { c with col := G }
def literalField (d : Exp Ω) (k : ℝ) (c : Frame d.b)
    (G : Fld d.b.U → Fld hWin) :=
  Measurable G ∧ ∀ h, restrictField (win (halfDisk (2*c.ρ))) (G h) =
    coordField (win (halfDisk (2*c.ρ))) c.F c.a (chi k)
      (shift h (d.θ * (Seed.flow k 0 0).σ))
end

end
section
namespace Transfer
def regular (U : Window) (z : ℂ) (v : Ray) : Prop :=
  let A := around U z
  Exhausts A (exhauster A) ∧ Ray.consistent (exhauster A) v ∧
    (∀ m, v m ∈ N20_0.planeCont ∧ Tendsto (v m).η atBot (𝓝 0)) ∧
    (∀ t, Ray.live A v t → (Ray.atClock A v t).atTip t) ∧
    regularLog A v
def exitRead (U : Window) (z : ℂ) (B : Window) (v : Ray) : PlaneRay :=
  let A := around U z
  let m := sInf {j | closure (points B) ⊆ points (exhauster A j)}
  (v m).exitRay B
def seam (k : ℝ) (B O : Window) (K : Kernel (Fld O) PlaneRay) : Prop :=
  IsMarkovKernel K ∧
  ∀ (U : Window) (m : ℂ → ℝ), properData U m → insideCompactly O U →
    Given (exitJoint (Seed.flow k 0 0) m B U) Prod.snd Prod.fst
      (fun T => K (restrictField O T))
def linked (U : Window) (z : ℂ) (P : Measure Ray) (B : Window)
    (R : Measure PlaneRay) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ v ∂P, regular U z v) ∧
    AEMeasurable (exitRead U z B) P ∧ P.map (exitRead U z B) = R
variable {k : ℝ} {e : Side} {Ω : Type} [MeasurableSpace Ω]
  {d : Exp Ω} {j : ℕ} {p : d.Plan}
-- 12d. Countably many *K's*, each fixed before disintegration.
def allLabels (d : Exp Ω) (p : d.Plan) (k : ℝ) (r : Rc) : Prop :=
  ∀ (l : ℕ) (V W : Window), rationalWindow V → rationalWindow W →
    let B := around V (d.z l)
    let O := around W (d.z l)
    exitWindow B O → insideCompactly O (around d.b.U (d.z l)) →
    ∃ K : Kernel (Fld O) PlaneRay, seam k B O K ∧
      ∀ᵐ x ∂p.R r, linked d.b.U (d.z l) ((p.K x.1).map (fun v => v l)) B
        (K (moveField O (d.z l) (d.θ * (Seed.flow k 0 0).σ) x.1))
def back (g : ℂ → ℂ) (y : ℂ) :=
  Classical.epsilon fun w => w ∈ closure trialDisk ∧ g w = y
def capChart (z : ℂ) (g : ℂ → ℂ) (a : ℂ → ℝ) : InteriorChart :=
  ⟨around (win (g '' trialDisk)) z, around (win trialDisk) Complex.I,
   (fun y => back g (y+z) - Complex.I), (fun w => g (w+Complex.I) - z),
   (fun w => a (w+Complex.I))⟩
def centerL (L : ℂ → ℂ → ℝ) (v w : ℂ) := L (v+Complex.I) (w+Complex.I)
def capOK (U : Window) (k : ℝ) (e : Side) (z : ℂ)
    (g : ℂ → ℂ) (a : ℂ → ℝ) (L : ℂ → ℂ → ℝ) :=
  let C := capChart z g a
  ContinuousOn g (closure trialDisk) ∧ InjOn g (closure trialDisk) ∧
  MapsTo g (closure trialDisk) (points U) ∧ g Complex.I = z ∧
  IsOpen (g '' trialDisk) ∧ PairLift (closure trialDisk) g L ∧
  C.good ∧ properData C.U (physMean k e C) ∧
  anchored (points C.V) C.g C.a (centerL L)
def inverseField (C : InteriorChart) (k : ℝ) (O : Window) (Y : Fld (C.image O)) :=
  coordField O C.f (fun y => -C.a (C.f y)) (chi k) Y
-- 12h
def joined (C : InteriorChart) (B : Window) (L : ℂ → ℂ → ℝ)
    (P Q : Measure PlaneRay) : Prop :=
  ∃ M, Coupling M P Q ∧ ∀ᵐ u ∂M, finalTurn C B (centerL L) u.1 u.2
-- 12i
def through (U : Window) (z : ℂ) (g : ℂ → ℂ)
    (L : ℂ → ℂ → ℝ) (V : ℕ → Window) (P Q : Measure Ray) : Prop :=
  (IsProbabilityMeasure P ∧ IsProbabilityMeasure Q) ∧
  (∀ᵐ v ∂P, regular U z v) ∧ (∀ᵐ w ∂Q, regular hWin Complex.I w) ∧
  ∀ m, let B := around (V m) z
       let C := capChart z g (fun _ => 0)
       ∃ M, Coupling M P Q ∧ ∀ᵐ u ∂M,
         finalTurn C B (centerL L) (exitRead U z B u.1)
           (exitRead hWin Complex.I (C.image B) u.2)
abbrev BallQ := ℚ × ℚ × ℚ
abbrev PairQ := BallQ × BallQ
def encloses (q : BallQ) (z : ℂ) (D : Set ℂ) : Prop :=
  let w := (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I
  0 < q.2.2 ∧ 10 * (q.2.2 : ℝ) < dist w z ∧ D ⊆ ball w (q.2.2 : ℝ)
structure Book where
  X : ℕ → Ray → Code
  F : ℕ → ℕ → PairQ → Set Ray
def Book.tail (b : Book) (i : ℕ) : Set Ray := ⋃ q : PairQ, ⋂ m : ℕ, b.F i m q
def reads (b : Book) (P : Measure Ray) (U : Window) (z : ℂ) (k θ : ℝ)
    (V : ℕ → Window) (phys wall : ℂ → ℂ) (corr : ℂ → ℂ → ℝ) : Prop :=
  (∀ i, Measurable (b.X i) ∧ MeasurableSet (b.tail i) ∧
    ∀ m q, MeasurableSet (b.F i m q) ∧ b.F i (m+1) q ⊆ b.F i m q) ∧
  ∀ᵐ v ∂P, ∀ i,
    exitCode U z v k θ V phys wall corr i (b.X i v) (v ∈ b.tail i) ∧
    let a := Passage.ray U z v k θ
    ∀ t : ℕ → ℝ, (∀ m, t m ∈ a.I ∧ phys (a.pos (t m)) ∉ points (V m) ∧
      ∀ u ∈ a.I, u < t m → phys (a.pos u) ∈ points (V m)) →
      ∀ m q, let S := a.pos '' Icc (t i) (t (max i m))
             (v ∈ b.F i m q ↔ encloses q.1 (phys z) (phys '' S) ∧
                                encloses q.2 Complex.I (wall '' S))
variable {U : Window} {z : ℂ} {θ : ℝ} {g : ℂ → ℂ} {a : ℂ → ℝ}
  {L : ℂ → ℂ → ℝ} {V : ℕ → Window} {P Q : Measure Ray} {b d' : Book}
-- 12k
def finiteMatch (b d' : Book) (i m : ℕ) (v w : Ray) :=
  (∀ q, v ∈ b.F i m q ↔ w ∈ d'.F i m q) ∧
  (∀ l ≤ m, (b.X i v).1 l = (d'.X i w).1 l) ∧
  ((∃ q, v ∈ b.F i m q) → (b.X i v).2 = (d'.X i w).2)
-- 12n
def won (k : ℝ) (e : Side) (w : Ray) :=
  ∃ T, (w,T) ∈ wallSet k e (Ioo (-1) 1)
end Transfer

end
section
namespace Versions
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {k : ℝ} {j n : ℕ}
abbrev Noise := ℕ → ℕ
def exhibits {X : Type} [MeasurableSpace X] (p : X → Prop) :=
  ∃ B : Set (X × Noise), MeasurableSet B ∧ ∀ x, p x ↔ ∃ u, (x,u) ∈ B
-- 13b
def flatFamily (F : Noise → Flattening) : Prop :=
  Measurable (fun x : Noise × ℂ => (F x.1).F x.2) ∧
  Measurable (fun x : Noise × ℂ × ℂ => (F x.1).L x.2.1 x.2.2) ∧
  (∀ u, PairLift univ (F u).F (F u).L) ∧
  ∀ f : Flattening, PairLift univ f.F f.L →
    ∃ u, (F u).F = f.F ∧ ∀ v w, v ≠ w → (F u).L v w = f.L v w
-- 13d
def sameRc (r s : Rc) : Prop :=
  r.1.1 = s.1.1 ∧ r.2 = s.2 ∧
  (∀ m, r.1.2 m ∈ N20_0.planeCont ∧ s.1.2 m ∈ N20_0.planeCont ∧
    N21_2.encodePlane (r.1.2 m) = N21_2.encodePlane (s.1.2 m))
abbrev Joint := Rc × Ray × Ray
def ok (d : Exp Ω) (n : ℕ) (u : Joint) : Prop :=
  let V := around d.b.U (d.z 0)
  Transfer.regular d.b.U (d.z 0) u.2.1 ∧ Ray.live V u.2.1 u.1.1.1 ∧
  Transfer.regular d.b.U (d.z (u.1.2.2.2 n)) u.2.2
-- 13g
def test (d : Exp Ω) (k : ℝ) (j n : ℕ) (u : Joint)
    (s t : ℝ) (f : Flattening) (m l : ℤ) :=
  let a := Passage.ray d.b.U (d.z 0) u.2.1 k d.θ
  let b := Passage.ray d.b.U (d.z (u.1.2.2.2 n)) u.2.2 k d.θ
  let T := u.1.1.1
  a.firstAt b T s t ∧
    b.earlier t ⊆ ball (a.pos u.1.2.2.1) (1 / ((j : ℝ) + 1)) ∧
    f.straight a s ∧ (∀ᶠ v in 𝓝[<] t, 0 < f.height d.e b v) ∧
    f.branches d.e a b s t m l ∧
    0 = b.offset - a.offset + ((l-m : ℤ) : ℝ)*period k ∧
    (∀ᶠ v in 𝓝[<] t, b.pos v ∉ a.earlier T)
def centered (d : Exp Ω) (u : Joint) :=
  Ray.live (around d.b.U (d.z 0)) u.2.1 u.1.2.2.1
-- 13i
def orig (d : Exp Ω) (n : ℕ) (x : Ω) : Joint :=
  (d.rc x, d.γ x 0, d.γ x (d.i x n))
def res (n : ℕ) (r : Rc) (v : Ray) (w : ℕ → Ray) : Joint :=
  (r,v,w (r.2.2.2 n))
def typical (d : Exp Ω) (k : ℝ) (n : ℕ) (u : Joint) :=
  ok d n u ∧ (u.1.2.2.1 < u.1.1.1 → centered d u)
variable {K : Kernel (Fld d.b.U) (ℕ → Ray)}
  {R : Kernel Rc (Input d.b)} {ρ : Ray → Rc}
end Versions
end
section
namespace Bound
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j n : ℕ} {e : Side} {r : Rc} {c : Frame d.b}
  {W : HField → Measure Ray} {S : Set WallSample} {B : Set Ray}
abbrev measureAt (d : Exp Ω) (p : d.Plan) (r : Rc) (x : Input d.b) (n : ℕ) :=
  (p.K x.1).map (fun w => w (r.2.2.2 n))
def sectionAt (d : Exp Ω) (p : d.Plan) (x : Input d.b) (n : ℕ) : Set Ray :=
  {v | (x.2,v) ∈ p.A n}
end Bound
end
section
namespace Diverge
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j : ℕ} {r : Rc} {c : Frame d.b} {S : Set WallSample}
end Diverge
end
section
namespace WallReadout
variable {k d : ℝ} {e : Side} {U : Window} {v : Ray}
def usable (U : Window) (v : Ray) :=
  regularLog U v ∧ (∀ m, v m ∈ N20_0.planeCont ∧ Tendsto (v m).η atBot (𝓝 0)) ∧
    (∀ m, Ray.endTime U v m < Ray.endTime U v (m+1) ∧
      ∀ t ≤ Ray.endTime U v m, (v m).absolute t = (v (m+1)).absolute t) ∧
    ∀ t, Ray.live U v t → (Ray.atClock U v t).atTip t
structure Reader where
  T : Ray → ℕ → ℝ
  Z : Ray × ℝ → ℂ
def correct (U : Window) (R : Reader) :=
  Measurable R.T ∧ Measurable R.Z ∧
    ∀ v, usable U v → R.T v = Ray.endTime U v ∧
      ∀ t, Ray.live U v t → R.Z (v,t) = Ray.logPath U v t
-- 5c
abbrev Ang := Ray × ℝ × ℝ → ℝ
def angles (U : Window) (A : Ang) :=
  Measurable A ∧ ∀ v, usable U v → ∀ s t : ℝ, s < t → Ray.live U v t →
    let I := {r | Ray.live U v r}
    let f := Ray.logPath U v
    A (v,s,t) = logSecants I f s t + expTurn (f s) (f t)
def pointR (R : Reader) (v : Ray) (t : ℝ) :=
  Complex.exp (R.Z (v,t)) + Complex.I
def xR (R : Reader) (v : Ray) :=
  limUnder atTop fun m : ℕ => (pointR R v (R.T v m)).re
def room (R : Reader) (v : Ray) :=
  ∀ m, ∃ r : ℚ, r < 2 ∧ ∀ t : ℚ, (t : ℝ) < R.T v m → ‖pointR R v t‖ ≤ (r : ℝ)
def ends (R : Reader) (v : Ray) :=
  ∀ ε : ℚ, 0 < ε → ∃ m, ∀ t : ℚ, R.T v m < (t : ℝ) →
    (∃ l, (t : ℝ) < R.T v l) → dist (pointR R v t) (xR R v : ℂ) ≤ (ε : ℝ)
def indexTest (R : Reader) (A : Ang) (v : Ray) (j : ℤ) :=
  ∀ᶠ m in atTop, Tendsto (fun l => A (v,R.T v m,R.T v l)) atTop
    (𝓝 (((xR R v : ℂ) - pointR R v (R.T v m)).arg + (j : ℝ)*fullTurn))
def decision (R : Reader) (A : Ang) (e : Side) (d : ℝ) (v : Ray) :=
  room R v ∧ ends R v ∧ xR R v ∈ Ioo (-d) d ∧ |xR R v| < 2 ∧
    indexTest R A v (e.select 0 1)
variable {R : Reader} {A : Ang} {x : WallSample}
end WallReadout
end
end Items
end IGBlueprint.Lib.N27_1.Q025
