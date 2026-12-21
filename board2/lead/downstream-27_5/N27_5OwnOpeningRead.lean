import IGBlueprint.Lib.N27_5CenteredGroundedBank
import IGBlueprint.Lib.N27_5CommonBankMatch
import IGBlueprint.Lib.N27_5ProperFieldMove

/-! The actual individual centered grounded mean is transported back
to the original physical field. On a smaller actual opening, its
corrected derivative-lift reading has both free flank limits and a
uniform bound, using the true odd grounded potential. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Classical Real N25Bank
open LQGMetric InteractingSLE.GFF

namespace IGBlueprint.Lib.N27_5OwnOpeningRead
open N27_5PhysicalOpening N27_5PhysicalPhase N27_5CenteredGroundedBank
open N27_5RepresentedPull N27_5GroundedBank N27_5GateBound N27_5RegularOpeningRead
open N27_5ProperFieldMove N29_1

/-- The physical read of the actual centered frozen mean. -/
def backField (W : Window) (z : ℂ) (k θ : ℝ) (M : Fld (around W z)) : Fld W :=
  pullAdd W (invFunOn (fun w=>w+z) (points (around W z))) (fun _=>-(θ*chi k)) M

/-- The exact physical individual survivor of the ordinary cut. -/
def survivor (W : Window) (e : PlaneRay) (q : ℝ) (z : ℂ) : Window :=
  win (points W\\(fun w : ℂ=>w+z) '' e.trace q)

/-- The original physical grounded mean representation and its
calibrated two-flank limits on an actual smaller individual collar. -/
structure OwnRead (W : Window) (e : PlaneRay) (q : ℝ) (z : ℂ) (k θ : ℝ)
    {S : Set ℂ} (P : Protected e q z (Seed.flow k 0 0).ρ S) (M : Fld (around W z)) where
  mean : ℂ→ℝ
  mean_harmonic : Harmonic (points (survivor W e q z)) mean
  mean_represents : Represents (backField W z k θ M) (points (survivor W e q z)) mean
  phase : Lift (halfDisk (3*P.o.R)) (physical e q z P.o) (ownPhase e q P.o)
  r : ℝ
  pos : 0<r
  small : r<3*P.o.R
  bound : ∃ C : ℝ,∀ w∈halfDisk r,|mean (physical e q z P.o w)-chi k*ownPhase e q P.o w|≤C
  flank : ∀ t∈Ioo (-r) r,t≠0→
    Tendsto (fun w=>mean (physical e q z P.o w)-chi k*ownPhase e q P.o w)
      (𝓝[H] (t:ℂ)) (𝓝 ((if t<0 then -lam k else lam k)-θ*chi k))

/-- The actual centered representative returns to the original
physical window by the same translation and constant insertion as
the individual-record split. -/
theorem exists_own_read {W : Window} (hW : W≠⊤) {e : PlaneRay} {q : ℝ} {z₀ : ℂ}
    {k θ : ℝ} (hk : flowing k) (hX : e.X q∈Ioo 0 fullTurn)
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    {S : Set ℂ} (P : Protected e q z₀ (Seed.flow k 0 0).ρ S)
    (hSW : S⊆points W) (hOwn : Disjoint ((fun w : ℂ=>w+z₀) '' e.trace q) S)
    (hKU : e.trace q⊆points (around W z₀)) {m : ℂ→ℝ}
    (hPD : properData (around W z₀) m) {M : Fld (around W z₀)}
    (hM : e.grounded (Seed.flow k 0 0) m q M) : Nonempty (OwnRead W e q z₀ k θ P M) := by
  let U := around W z₀
  let p := Seed.flow k 0 0
  let A : Window := ⟨points U\\e.trace q,U.isOpen.sdiff hK.isClosed⟩
  let B := survivor W e q z₀
  let F (w : ℂ) := w-z₀
  have hB : points B=points W\\(fun w : ℂ=>w+z₀) '' e.trace q :=
    (W.isOpen.sdiff (hK.image (continuous_id.add_const _)).isClosed).interior_eq
  have hMap : MapsTo F (points W) (points U) := by
    intro w hw
    change w-z₀∈points (around W z₀)
    rw [points_around_eq hW]
    simpa using hw
  have hMapA : MapsTo F (points B) (points A) := by
    intro w hw
    rw [hB] at hw
    refine ⟨hMap hw.1,?_⟩
    intro he
    exact hw.2 ⟨F w,he,sub_add_cancel _ _⟩
  obtain ⟨g,hg,hRep,r,hr,hrR,hOdd⟩ := exists_centered_bank hf hK P hPD.1.1 hPD.1.2
    (show A≤U from diff_subset) rfl hKU (fun w hw=>hMap (hSW hw)) hOwn p hPD.2.2.2.2 hM
  have hD : DifferentiableOn ℂ F (points W) := (differentiable_id.sub_const _).differentiableOn
  have hI : InjOn F (points W) := fun _ _ _ _ he=>sub_right_inj.1 he
  let m₀ (w : ℂ) := g (F w)-θ*chi k
  have hBW : B≤W := by
    change points B⊆points W
    rw [hB]
    exact diff_subset
  obtain ⟨hHarm,hRep'⟩ := represents_pull_const (M:=M) (m:=g) (A:=B) (B:=A)
    hBW hD hI hMap hMapA hg hRep (-θ*chi k)
  have hInv : EqOn (invFunOn (fun w=>w+z₀) (points U)) F (points W) := by
    intro w hw
    have h := (around_translate_bij hW z₀).2.injOn.leftInvOn_invFunOn (hMap hw)
    change invFunOn (fun w=>w+z₀) (points U) (F w+z₀)=F w at h
    simpa [F] using h
  have hBack : backField W z₀ k θ M=pullAdd W F (fun _=>-θ*chi k) M := by
    unfold backField
    exact N4_6FieldRead.pullAdd_congr_on M hInv (fun _ _=>by ring)
  have hRep₀ : Represents (backField W z₀ k θ M) (points B) m₀ := by
    rw [hBack]
    simpa [m₀,sub_eq_add_neg,neg_mul] using hRep'
  have hR : 0<P.o.R := P.valid.2.1
  have hz : 8*P.o.R<P.target.im := P.valid.2.2.1
  obtain ⟨hPhase,hMean⟩ := physical_lift_mean hf hk z₀ P.target (N27_5SmallOpening.radius P.index) P.anchor
    (by rw [←P.o_eq];exact hR) (by rw [←P.o_eq];exact hz)
  have hPhase' : Lift (halfDisk (3*P.o.R)) (physical e q z₀ P.o) (ownPhase e q P.o) := by rw [P.o_eq];exact hPhase
  have hMean' : ∀ w∈halfDisk (3*P.o.R),e.mean p q (physical e q z₀ P.o w-z₀)-chi k*ownPhase e q P.o w=
      P.o.a.harmonic p.q p.C (P.o.f w)+P.o.correction p.q p.b w := by rw [P.o_eq];exact hMean
  obtain ⟨δ,hδ,hδR,hFlank⟩ := ordinary_free_opening_limit hk hX P.target (N27_5SmallOpening.radius P.index) P.anchor
    (by rw [←P.o_eq];exact hR) (by rw [←P.o_eq];exact hz)
  have hδR' : δ<3*P.o.R := by rw [P.o_eq];exact hδR
  have hFlank' : ∀ t∈Ioo (-δ) δ,t≠0→Tendsto
      (fun w=>P.o.a.harmonic p.q p.C (P.o.f w)+P.o.correction p.q p.b w)
      (𝓝[H] (t:ℂ)) (𝓝 (if t<0 then -lam k else lam k)) := by rw [P.o_eq];exact hFlank
  let s := min r δ/2
  have hs : 0<s := half_pos (lt_min hr hδ)
  have hsr : s<r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have hsδ : s<δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  have hsR : s<3*P.o.R := hsr.trans hrR
  obtain ⟨C,hC⟩ := odd_correction_bound hsr hOdd
  obtain ⟨hL,hD'⟩ := opening_log_specs (-e.U q) (-(e.U q+e.X q)) p.ρ P.target
    (N27_5SmallOpening.radius P.index) P.anchor (by rw [←P.o_eq];exact hR) (by rw [←P.o_eq];exact hz)
  obtain ⟨C₀,hC₀⟩ := opening_mean_bound (o:=P.o) (p:=p) hsR
    (by rw [P.o_eq];exact hL.1.continuousOn) (by rw [P.o_eq];exact hD'.1.continuousOn)
  have hValue (w : ℂ) (hw : w∈halfDisk s) :
      m₀ (physical e q z₀ P.o w)-chi k*ownPhase e q P.o w=
        (g-e.mean p q) (physical e q 0 P.o w)+
        (P.o.a.harmonic p.q p.C (P.o.f w)+P.o.correction p.q p.b w)-θ*chi k := by
    have hEq := congrFun (center_eq e q z₀ P.o) w
    have hMean := hMean' w ⟨hw.1,ball_subset_ball hsR.le hw.2⟩
    change g (physical e q z₀ P.o w-z₀)-θ*chi k-chi k*ownPhase e q P.o w=
      g (physical e q 0 P.o w)-e.mean p q (physical e q 0 P.o w)+_ -θ*chi k
    rw [hEq,←hMean]
    ring
  refine ⟨⟨m₀,hHarm,hRep₀,hPhase',s,hs,hsR,⟨C+C₀+|θ*chi k|,?_⟩,?_⟩⟩
  · intro w hw
    rw [hValue w hw]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hC w hw) (hC₀ w hw))) le_rfl)
  · intro t ht ht0
    have htR : t∈Ioo (-r) r := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have htδ : t∈Ioo (-δ) δ := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hLim := ((oddAcross_base_limit hOdd htR).add (hFlank' t htδ ht0)).sub tendsto_const_nhds
    rw [zero_add] at hLim
    refine hLim.congr' ?_
    have htB : (t:ℂ)∈ball (0:ℂ) s := by rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_lt];exact ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htB)] with w hwH hwB
    exact (hValue w ⟨hwH,hwB⟩).symm

end IGBlueprint.Lib.N27_5OwnOpeningRead

#print axioms IGBlueprint.Lib.N27_5OwnOpeningRead.exists_own_read
