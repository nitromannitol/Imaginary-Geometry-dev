import IGBlueprint.Lib.N27_6FinFlt
import IGBlueprint.Lib.N27_6FinJnt
import IGBlueprint.Lib.N27_6FinDia
import IGBlueprint.Lib.N27_6FinHrm
import IGBlueprint.Lib.N27_6FinPoc
import IGBlueprint.Lib.N37_2FinRnd
import IGBlueprint.Lib.N29_7FinIndex
import IGBlueprint.Lib.N29_8FinMean

/-!
# Node 27.6: the final field, its parts

`Fib`: what is used of the field given the whole ray: its law off the ray, the values of its mean at the wall and at the banks of
the earlier parts of the ray, and a bound of the mean by a small power of the distance to the ray. `Fibres`, `Planes` are the almost
sure statements; `Flank`, `WallSide`, `Bounded` are deterministic. `finalField_of` is the compiled assembly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall

/-- The field given the ray `γ`, with the mean `g` on the window `V` off the ray. -/
structure Fib (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar) (γ : Ray) (μ : Measure (Fld U)) (V : Window)
    (g : ℂ → ℝ) : Prop where
  sub : V ≤ U
  pts : points V = points U \ Ray.rangeAt U 0 γ
  har : Harmonic (points V) g
  law : μ.map (restrictField V) = gffLaw V g
  wall : ∀ y ρ : ℝ, 0 < ρ → H ∩ ball (y : ℂ) ρ ⊆ halfDisk W.r → MapsTo W.f (H ∩ ball (y : ℂ) ρ) (points V) →
    Tendsto (fun z => g (W.f z) - m (W.f z)) (𝓝[H] (y : ℂ)) (𝓝 0)
  path : ∀ (q : ℚ) (e : PlaneRay), N29_7Fin.Fine e → (q : ℝ) ∈ Alive U γ → Ray.atClock U γ q = e.absolute q →
    ∀ θ ρ : ℝ, 0 < ρ → MapsTo (fun y => Complex.exp (N29_7Fin.Psi e q y)) (H ∩ ball (θ : ℂ) ρ) (points V) →
      Tendsto (fun y => g (Complex.exp (N29_7Fin.Psi e q y)) - e.extMean p q (Complex.exp (N29_7Fin.Psi e q y)))
        (𝓝[H] (θ : ℂ)) (𝓝 0)
  grow : ∀ k : ℕ, ∃ C : ℝ, ∀ (w : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → ball w δ ⊆ points V →
    |g w - m w| ^ (2 * k) ≤ C * (δ⁻¹) ^ 4 * (1 + ‖w‖) ^ 4

/-- Part 1. The field given the whole ray. -/
def Fibres : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar), p.good → p.q < 4 →
  properData U m → W.good p U m → ∀ K : Ray → Measure (Fld U), Given (maximal p U m) Prod.fst Prod.snd K →
    ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∃ V g, Fib p U m W γ (K γ) V g

/-- The ray up to a live rational time is a fine plane ray. -/
def Plane (U : Window) (γ : Ray) : Prop := ∀ q : ℚ, (q : ℝ) ∈ Alive U γ →
  ∃ e : PlaneRay, N29_7Fin.Fine e ∧ Ray.atClock U γ q = e.absolute q

/-- Part 2. -/
def Planes : Prop := ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
  ∀ᵐ γ ∂(maximal p U m).map Prod.fst, Plane U γ

/-- The mean in the sector, corrected. -/
def secMean (p : Seed) (W : WallCollar) (S : Sector) (α : ℂ → ℝ) (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  g (W.f (S.f z)) + W.correction p (S.f z) - p.σ * α z

/-- The frame of the deterministic parts. -/
def AtSector (R : Seed → (U : Window) → (ℂ → ℝ) → WallCollar → Ray → ℤ → ℝ → Side → ℝ → Sector → (ℂ → ℝ) →
    (ℂ → ℝ) → Prop) : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ) (W : WallCollar) (γ : Ray) (μ : Measure (Fld U)) (V : Window) (g : ℂ → ℝ),
    p.good → p.q < 4 → properData U m → W.good p U m → Nice U γ → ¬ Ray.lands U 0 γ pole →
      Plane U γ → Fib p U m W γ μ V g →
    ∀ j x, W.lands U p γ j x → ∀ (e : Side) d, (W.arm U p γ j).wallGap p.q x W.value e d →
      ∀ S α, W.sector U p γ j x e S α → R p U m W γ j x e d S α g

/-- Part 3. The value on the side of the path. -/
def Flank : Prop := AtSector fun p _ _ W _ _ _ e d S α g => ∀ y ∈ e.ray, |y| < S.r →
  Tendsto (secMean p W S α g) (𝓝[H] (y : ℂ)) (𝓝 (W.value + d))

/-- Part 4. The value on the side of the wall. -/
def WallSide : Prop := AtSector fun p _ _ W _ _ _ e _ S α g => ∀ y ∈ e.opp.ray, |y| < S.r →
  Tendsto (secMean p W S α g) (𝓝[H] (y : ℂ)) (𝓝 W.value)

/-- Part 5. The bound near the landing. -/
def Bounded : Prop := AtSector fun p _ _ W _ _ _ _ _ S α g => ∃ C ρ : ℝ, 0 < ρ ∧ ∀ z ∈ halfDisk ρ,
  |secMean p W S α g z| ≤ C / Real.sqrt z.im

theorem ray_or (e : Side) {t : ℝ} (ht : t ≠ 0) : t ∈ e.ray ∨ t ∈ e.opp.ray := by
  rcases lt_or_gt_of_ne ht with h | h <;> cases e <;> simp [Side.ray, Side.opp, Side.sign, h]

theorem heights_left {k v t : ℝ} : (t < 0 → (Word.one .left 0 v).heights k t = -lam k * (1 + v)) ∧
    (0 < t → (Word.one .left 0 v).heights k t = lam k) := by
  show (_ → (⟨[(0, v)], []⟩ : Word).heights k t = _) ∧ (_ → (⟨[(0, v)], []⟩ : Word).heights k t = _)
  unfold Word.heights InteractingSLE.forceBoundaryData
  constructor <;> intro ht
  · rw [ite_eq_left ht, N4_6.sum_single, ite_eq_left (show t < (⟨[(0, v)], []⟩ : Word).xL ⟨0, by simp⟩ from ht)]
    rfl
  · rw [ite_eq_right (not_lt.2 ht.le), Finset.sum_eq_zero fun i _ => i.elim0]
    rw [add_zero, mul_one]; rfl

theorem heights_right {k v t : ℝ} : (t < 0 → (Word.one .right 0 v).heights k t = -lam k) ∧
    (0 < t → (Word.one .right 0 v).heights k t = lam k * (1 + v)) := by
  show (_ → (⟨[], [(0, v)]⟩ : Word).heights k t = _) ∧ (_ → (⟨[], [(0, v)]⟩ : Word).heights k t = _)
  unfold Word.heights InteractingSLE.forceBoundaryData
  constructor <;> intro ht
  · rw [ite_eq_left ht, Finset.sum_eq_zero fun i _ => i.elim0]
    rw [add_zero, mul_one]; rfl
  · rw [ite_eq_right (not_lt.2 ht.le), N4_6.sum_single, ite_eq_left (show (⟨[], [(0, v)]⟩ : Word).xR ⟨0, by simp⟩ ≤ t from ht.le)]
    rfl

/-- The heights of the outgoing word. -/
theorem outW_heights {k : ℝ} (hk : 0 < k) (e : Side) (d : ℝ) :
    (∀ t ∈ e.ray, (outW k e d).heights k t = e.sign * lam k) ∧
      ∀ t ∈ e.opp.ray, (outW k e d).heights k t = e.sign * lam k - d := by
  have hl := (lam_pos' hk).ne'
  constructor <;> intro t ht <;> cases e <;>
    simp only [Side.ray, Side.opp, Side.sign, mem_ofPred_eq, neg_mul, one_mul, neg_pos] at ht <;>
    simp only [outW, Side.opp, Side.sign]
  · rw [heights_right.1 ht]; ring
  · rw [heights_left.2 ht]; ring
  · rw [heights_right.2 ht]; field_simp; ring
  · rw [heights_left.1 ht]; field_simp; ring

theorem hCap_fits {V : Window} (hV : LQGMetric.ZBAdmissible V) {R : ℝ} (hR : 2 < R) {f : ℂ → ℂ} {β : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (halfDisk R)) (hi : InjOn f (halfDisk R)) (hm : MapsTo f (halfDisk R) (points V))
    (hβ : Lift (halfDisk R) f β)
    (hb : ∀ t : ℝ, |t| < R → ∀ K ⊆ points V, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    Corridor.fits ⟨hCap R, hCap 2, 1, -1, f, β⟩ V := by
  have hR0 : 0 < R := by linarith
  have hO : points (hCap R) = halfDisk R := hCap_pts R
  let C : Corridor := ⟨hCap R, hCap 2, 1, -1, f, β⟩
  have hcon : ∀ x : ℝ, x ∈ C.contacts → |x| ≤ 2 := fun x hx => by
    have := (closure_hCap 2 hx).2
    rwa [Complex.norm_real, Real.norm_eq_abs] at this
  have hint : ∀ x : ℝ, |x| < 2 → x ∈ interior C.contacts := fun x hx => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    show (y : ℂ) ∈ closure (points (hCap 2))
    rw [hCap_pts]
    have h1 : (y : ℂ) ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hy
    rw [halfDisk, inter_comm]
    exact isOpen_ball.inter_closure ⟨h1, N27_1Fin.real_closure_H y⟩
  have hreg : ∀ r : ℝ, 0 < r → IsRegion (points (hCap r)) := fun r hr => by
    rw [hCap_pts]; exact ⟨(halfDisk_simply hr).1, (halfDisk_simply hr).2.1⟩
  have hne : (points V).Nonempty := by
    obtain ⟨z, hz⟩ := (halfDisk_simply hR0).2.1.nonempty
    exact ⟨f z, hm hz⟩
  refine ⟨⟨hne, hV⟩, hreg R hR0, ?_, hreg 2 two_pos, ?_, ?_, ?_, ?_, hint 1 (by norm_num),
    hint (-1) (by norm_num), ?_, ?_, ?_, ?_, fun x hx => ⟨R - 2, by linarith, ?_, fun t ht K hK hKc => ?_⟩⟩
  · show points (hCap R) ⊆ H
    rw [hO]; exact inter_subset_left
  · exact (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_closure fun z hz =>
      mem_closedBall_zero_iff.2 (closure_hCap 2 hz).2
  · rintro z ⟨h1, h2⟩
    show z ∈ points (hCap R)
    rw [hO]; exact ⟨h2, mem_ball_zero_iff.2 ((closure_hCap 2 h1).2.trans_lt hR)⟩
  · show points (hCap 2) ⊆ points (hCap R)
    rw [hO, hCap_pts]; exact fun z hz => ⟨hz.1, ball_subset_ball hR.le hz.2⟩
  · show (1 : ℝ) ≠ -1
    norm_num
  · show DifferentiableOn ℂ f (points (hCap R)); rw [hO]; exact hd
  · show InjOn f (points (hCap R)); rw [hO]; exact hi
  · show MapsTo f (points (hCap R)) _; rw [hO]; exact hm
  · show Lift (points (hCap R)) f β; rw [hO]; exact hβ
  · rintro z ⟨h1, h2⟩
    show z ∈ points (hCap R)
    rw [hO]
    refine ⟨h2, mem_ball_zero_iff.2 ?_⟩
    have h3 := mem_ball_iff_norm.1 h1
    have h4 : ‖(x : ℂ)‖ ≤ 2 := by rw [Complex.norm_real]; exact hcon x hx
    have := norm_le_norm_add_norm_sub' z (x : ℂ)
    linarith
  · have hxa := abs_le.1 (hcon x hx)
    exact hb t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) K hK hKc

section
variable {p : Seed} {U V : Window} {m g : ℂ → ℝ} {W : WallCollar} {γ : Ray} {μ : Measure (Fld U)}
  {j : ℤ} {x : ℝ} {e : Side} {S : Sector} {α : ℂ → ℝ}

theorem Fib.maps (F : Fib p U m W γ μ V g) (hW : W.good p U m) (hS : W.sector U p γ j x e S α) :
    MapsTo (W.f ∘ S.f) (halfDisk S.r) (points V) := fun z hz => by
  obtain ⟨-, -, -, -, -, -, -, h1, h2, -⟩ := hS
  rw [F.pts]
  exact ⟨hW.1.2.2.2.1 (h1 hz), disjoint_left.1 h2 ⟨z, hz, rfl⟩⟩

theorem posAt_range (h : N28_2Fin.Fine U γ) {t : ℝ} (ht : t ∈ Alive U γ) : posAt U γ t ∈ Ray.rangeAt U 0 γ := by
  have hw' := h.walks
  obtain ⟨i, hi⟩ := ht
  refine mem_iUnion.2 ⟨i, ?_⟩
  have h1 : (Ray.geometry U 0 γ i).finiteTrace = (· + (0 : ℂ)) '' (γ i).trace (Ray.endTime U γ i) := by
    have := N25_1Fin.finiteTrace_prefix (hw'.frozen i) (hw'.continuous_η i) (hw'.geo i).1 0
    unfold Ray.geometry
    rw [N25_6Fin.around_zero]
    exact this
  rw [h1]
  refine ⟨(γ i).η t, Or.inr ⟨t, hi, rfl⟩, ?_⟩
  show (γ i).η t + 0 = _
  rw [add_zero, (hw'.read hi).2]

/-- Points of the closed half disk of a sector. -/
theorem real_mem {r t : ℝ} (ht : |t| < r) : (t : ℂ) ∈ closure (halfDisk r) :=
  mem_clHalf (by simp) (by rw [Complex.norm_real]; exact ht)

/-- The chart of a sector at the diameter. -/
theorem sector_lim (hS : W.sector U p γ j x e S α) {t : ℝ} (ht : |t| < S.r) :
    Tendsto S.f (𝓝[H] (t : ℂ)) (𝓝[halfDisk W.r] (S.f t)) := by
  obtain ⟨h0, -, -, -, h1, h2, -, h3, -⟩ := hS
  have h4 : 𝓝[H] (t : ℂ) = 𝓝[halfDisk S.r] (t : ℂ) := (halfDisk_ball (abs_lt.1 ht)).symm
  rw [h4]
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((h1 t (real_mem ht)).mono_left (nhdsWithin_mono _ subset_closure))
    (eventually_mem_nhdsWithin.mono fun z hz => h3 hz)

theorem Fib.leaves (F : Fib p U m W γ μ V g) (hW : W.good p U m) (hN : N28_2Fin.Fine U γ) (hx : x ∈ Ioo (-W.r) W.r)
    (hS : W.sector U p γ j x e S α) {t : ℝ}
    (ht : |t| < S.r) {K : Set ℂ} (hK : K ⊆ points V) (hKc : IsCompact K) : ∀ᶠ z in 𝓝[H] (t : ℂ), (W.f ∘ S.f) z ∉ K := by
  have hl := sector_lim hS ht
  have hS' := hS
  obtain ⟨-, -, -, -, h1, h2, -, h3, -, h4, s, hs, -, h5, h6⟩ := hS'
  have key : (∃ y : ℝ, y ∈ Ioo (-W.r) W.r ∧ S.f t = y) ∨ t ∈ e.ray := by
    by_cases h0 : t = 0
    · exact Or.inl ⟨x, hx, by rw [h0, Complex.ofReal_zero, h2]⟩
    · rcases ray_or e h0 with h | h
      · exact Or.inr h
      · obtain ⟨a1, a2, -⟩ := h4 t h ht
        have a3 : S.f t = ((S.f t).re : ℂ) := Complex.ext rfl (by simp [a1])
        refine Or.inl ⟨_, ?_, a3⟩
        rw [a3, Complex.norm_real] at a2
        exact abs_lt.1 a2
  rcases key with ⟨y, hy, he⟩ | hr
  · rw [he] at hl
    exact hl.eventually (hW.1.2.2.2.2 y hy K (hK.trans F.sub) hKc)
  · have h7 : S.f t ∈ (W.arm U p γ j).pos '' ((W.arm U p γ j).I ∩ Ioi s) := by
      rw [← h5]; exact ⟨t, ⟨t, ⟨hr, ht⟩, rfl⟩, rfl⟩
    obtain ⟨u, ⟨hu, hsu⟩, he⟩ := h7
    obtain ⟨h8, h9⟩ := h6 u hu hsu
    have hu' : u ∈ Alive U γ := by rw [arm_I] at hu; exact hu
    have h9 : W.f ((W.arm U p γ j).pos u) = posAt U γ u := by
      rw [h9]; show (Ray.atClock (around U 0) γ u).η u + 0 = _
      rw [N25_6Fin.around_zero, add_zero]; rfl
    have h10 : posAt U γ u ∉ K := fun h => by
      have := hK h
      rw [F.pts] at this
      exact this.2 (posAt_range hN hu')
    rw [← he] at hl
    have h11 : ContinuousAt W.f ((W.arm U p γ j).pos u) :=
      hW.1.2.1.continuousOn.continuousAt ((halfDisk_simply hW.1.1).1.mem_nhds h8)
    have h12 : Tendsto (W.f ∘ S.f) (𝓝[H] (t : ℂ)) (𝓝 (posAt U γ u)) := by
      rw [← h9]; exact h11.tendsto.comp (hl.mono_right nhdsWithin_le_nhds)
    exact h12.eventually (hKc.isClosed.isOpen_compl.mem_nhds h10)
end

/-- **The final field from its parts.** -/
theorem finalField_of (h1 : Fibres) (h2 : Planes) (h3 : Flank) (h4 : WallSide) (h5 : Bounded) : FinalField := by
  intro p U m W hp hq hU hW
  obtain ⟨hstd, hstdQ, hnice⟩ := max_std hp hq hU
  have hprob : IsProbabilityMeasure (maximal p U m) := (rec_lawG hp hq hU 0 0).1
  obtain ⟨K, -, -, hK⟩ := N30_4Fin.given_condF (P := maximal p U m) (F := Prod.fst) (D := Prod.snd)
    measurable_fst.aemeasurable measurable_snd.aemeasurable
  refine ⟨K, hK, ?_⟩
  filter_upwards [h1 p U m W hp hq hU hW K hK, h2 p U m hp hq hU, hnice, noPole p U m W hp hq hU hW] with γ ⟨V, g, F⟩ hP hN hnp
  intro j x hl e d hd S α hS
  have hx : x ∈ Ioo (-W.r) W.r := hl.1
  replace hnp := hnp j x hl
  have hS' := hS
  obtain ⟨hr, hα, hT, hSi, hSc, hS0, hSd, hSm, -⟩ := hS'
  have hR0 : 0 < S.r := by linarith
  have hOo : IsOpen (halfDisk S.r) := (halfDisk_simply hR0).1
  have a3 := h3 p U m W γ (K γ) V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS
  have a4 := h4 p U m W γ (K γ) V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS
  obtain ⟨C, ρ, hρ, a5⟩ := h5 p U m W γ (K γ) V g hp hq hU hW hN hnp hP F j x hl e d hd S α hS
  set f : ℂ → ℂ := W.f ∘ S.f with hf
  set t : ℂ → ℝ := fun z => W.correction p (S.f z) - p.σ * α z + e.sign * lam p.q - d - W.value with ht
  have hcl : halfDisk S.r ⊆ closure (halfDisk S.r) := subset_closure
  have hfd : DifferentiableOn ℂ f (halfDisk S.r) := hW.1.2.1.comp hSd hSm
  have hfi : InjOn f (halfDisk S.r) := hW.1.2.2.1.comp (hSi.mono hcl) hSm
  have hfm : MapsTo f (halfDisk S.r) (points V) := F.maps hW hS
  have hβ : Lift (halfDisk S.r) f fun z => W.arg (S.f z) + α z :=
    N14_1.lift_comp_on hOo (halfDisk_simply hW.1.1).1 hW.1.2.1 hSd hSm hW.2.1 hα.1
  have hfit := hCap_fits (V := V) (InteractingSLE.GFF.zbAdmissible_mono F.sub hU.1.2) hr hfd hfi hfm hβ
    fun t ht K hK hKc => F.leaves hW hN.fine hx hS ht hK hKc
  have hαh : Harmonic (halfDisk S.r) α := N4_1.harmonicOnNhd_lift hOo hSd hα.1
  have hco : Harmonic (halfDisk S.r) fun z => W.correction p (S.f z) := fun z hz =>
    N4_1.harmonicAt_comp (correction_harm hW (S.f z) (hSm hz)) (hSd.analyticAt (hOo.mem_nhds hz))
  have hth : Harmonic (halfDisk S.r) t := fun z hz => by
    have b1 := (hco z hz).sub ((hαh z hz).const_smul (c := p.σ))
    have b2 : InnerProductSpace.HarmonicAt (fun _ : ℂ => e.sign * lam p.q - d - W.value) z :=
      InnerProductSpace.harmonicAt_const _
    have b3 := b1.add b2
    refine (InnerProductSpace.harmonicAt_congr_nhds (Eventually.of_forall fun y => ?_)).1 b3
    simp only [ht, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hgf : Harmonic (halfDisk S.r) fun z => g (f z) := fun z hz =>
    N4_1.harmonicAt_comp (F.har (f z) (hfm hz)) (hfd.analyticAt (hOo.mem_nhds hz))
  set w := outW p.q e d with hw
  obtain ⟨hmh, ⟨B, hB⟩, hml⟩ := mean_ext w p.q
  obtain ⟨hh1, hh2⟩ := outW_heights hp.1 e d
  set u : ℂ → ℝ := fun z => g (f z) + t z - w.mean p.q z with hu
  have huh : Harmonic (halfDisk S.r) u := fun z hz => ((hgf z hz).add (hth z hz)).sub (hmh z hz.1)
  have hus : ∀ z, u z = secMean p W S α g z + (e.sign * lam p.q - d - W.value) - w.mean p.q z := fun z => by
    show g (W.f (S.f z)) + (W.correction p (S.f z) - p.σ * α z + e.sign * lam p.q - d - W.value) - w.mean p.q z = _
    unfold secMean; ring
  have hside : ∀ y : ℝ, y ≠ 0 → |y| < S.r → Tendsto u (𝓝[H] (y : ℂ)) (𝓝 0) := by
    intro y hy hyr
    have b1 : Tendsto (w.mean p.q) (𝓝[H] (y : ℂ)) (𝓝 (w.heights p.q y)) := hml y (one_mark hy)
    have b2 : Tendsto (secMean p W S α g) (𝓝[H] (y : ℂ)) (𝓝 (w.heights p.q y - (e.sign * lam p.q - d - W.value))) := by
      rcases ray_or e hy with h | h
      · rw [hh1 y h]; convert a3 y h hyr using 2; ring
      · rw [hh2 y h]; convert a4 y h hyr using 2; ring
    have b3 := (b2.add_const (e.sign * lam p.q - d - W.value)).sub b1
    rw [sub_add_cancel, sub_self] at b3
    exact b3.congr fun z => (hus z).symm
  obtain ⟨δ, hδ, M, hM⟩ : ∃ δ > 0, ∃ M, ∀ z ∈ halfDisk δ, |u z| ≤ M := by
    set R := min S.r (min ρ 1) with hR
    have hRp : 0 < R := lt_min hR0 (lt_min hρ one_pos)
    have hRs : halfDisk R ⊆ halfDisk S.r := fun z hz => ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
    refine remov (C := |C| + |e.sign * lam p.q - d - W.value| + |B|) hRp (fun z hz => huh z (hRs hz)) (fun z hz => ?_)
      fun y hy hyr => hside y hy (hyr.trans_le (min_le_left _ _))
    have hzi : 0 < z.im := hz.1
    have b1 := a5 z ⟨hz.1, ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.2⟩
    have b2 := hB z hz.1
    have b3 : z.im ≤ 1 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans
      ((mem_ball_zero_iff.1 hz.2).le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have b4 : 0 < Real.sqrt z.im := Real.sqrt_pos.2 hzi
    have b5 : 1 ≤ 1 / Real.sqrt z.im := by rw [le_div_iff₀ b4, one_mul]; exact Real.sqrt_le_one.2 b3
    have b6 : C / Real.sqrt z.im ≤ |C| * (1 / Real.sqrt z.im) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (le_abs_self _) b4.le
    have b7 := le_mul_of_one_le_right (abs_nonneg (e.sign * lam p.q - d - W.value)) b5
    have b8 := le_mul_of_one_le_right (abs_nonneg B) b5
    have b9 := abs_sub (secMean p W S α g z + (e.sign * lam p.q - d - W.value)) (w.mean p.q z)
    have b10 := abs_add_le (secMean p W S α g z) (e.sign * lam p.q - d - W.value)
    rw [hus z, div_eq_mul_one_div, add_mul, add_mul]
    linarith [le_abs_self B]
  have key := HarmRemovable.tendsto_zero_of_finite (x := 0) (ρ := S.r) (finite_singleton (0 : ℝ)) (u := u)
    (by rw [Complex.ofReal_zero, inter_comm]; exact huh)
    (fun y hy _ => by
      obtain rfl : y = 0 := hy
      exact ⟨δ, hδ, M, fun z hz => hM z ⟨hz.2, by have := hz.1; rwa [Complex.ofReal_zero] at this⟩⟩)
    fun y hy hy0 => hside y hy0 (abs_lt.2 (by simpa using hy))
  have hE : Equivalent ((gffLaw V g).map (pullAdd (hCap 2) f t)) ((w.field p.q).map (restrictField (hCap 2))) := by
    refine comparison_add (C := ⟨hCap S.r, hCap 2, 1, -1, f, fun z => W.arg (S.f z) + α z⟩) hfit F.har
      (by show Harmonic (points (hCap S.r)) _; rw [hCap_pts]; exact hth) fun y hy => ⟨S.r - 2, by linarith, fun s hs => ?_⟩
    have b1 : |y| ≤ 2 := by
      have := (closure_hCap 2 hy).2
      rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have b2 := abs_le.1 b1
    exact key s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub2 : points (hCap 2) ⊆ halfDisk S.r := by
    rw [hCap_pts]; exact fun z hz => ⟨hz.1, ball_subset_ball hr.le hz.2⟩
  have hrf : W.reflectedField p d e S α = fun h : Fld U => pullAdd (hCap 2) f t (restrictField V h) := by
    funext h
    exact (N25_6Fin.pullAdd_restr (hfd.mono hsub2) (hfi.mono hsub2) (fun z hz => hfm (hsub2 hz)) F.sub
      (hth.continuousOn.mono hsub2) h).symm
  have hmp : Measurable (pullAdd (hCap 2) f t : Fld V → Fld (hCap 2)) := by
    refine N25_2.measurable_fld_iff.2 fun φ => ?_
    obtain ⟨ψ, hψ, -⟩ := N21_2Fin.exists_push (hfd.mono hsub2) (hfi.mono hsub2) (fun z hz => hfm (hsub2 hz)) φ
    have := fun h : Fld V => hψ.apply (hfd.mono hsub2) (hfi.mono hsub2) (fun z hz => hfm (hsub2 hz))
      (hth.continuousOn.mono hsub2) h
    simp only [this]
    exact (N25_2.measurable_eval ψ).add_const _
  rw [hrf]
  have : (K γ).map (fun h : Fld U => pullAdd (hCap 2) f t (restrictField V h)) =
      ((K γ).map (restrictField V)).map (pullAdd (hCap 2) f t) :=
    (Measure.map_map hmp (N2_3R.measurable_restrictField F.sub)).symm
  rw [this, F.law]
  exact hE

end IGBlueprint.Lib.N27_6Fin
