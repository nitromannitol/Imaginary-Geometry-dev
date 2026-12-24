import IGBlueprint.Lib.N72_1FinSrc
import IGBlueprint.Lib.N72_8FinSta
import IGBlueprint.Lib.N72_6FinLclCod
import IGBlueprint.Lib.N72_5FinLap

/-!
# Node 72.1: the common start of the projected banks at the critical weight

`common_start`: if both banks begin with arcs of their source rays (`N72_8Fin.Starts`) and the lines of the two source rays differ by one sheet, the projected banks
begin with the same arc. `common_ae`: this holds almost surely for `p.r = p.a₀`. `backs`: the last clause of the text is part of `shape`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne)
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (shape banks)
open IGBlueprint.Lib.N72_8Fin (Starts rayArc arcFun arc_cont Fair Read)

variable {p : ConeProfile} {x : DiskPair} {Z : BankPair}

/-- The projection of a point given by its logarithm. -/
theorem cone_wp (v : ℂ) : coneProjection (wp (-Complex.I * v)) = pt (Complex.exp v) := by
  have h : N72_3Fin.Lap.cu (wp (-Complex.I * v)) = -Complex.I * v := N72_3Fin.Lap.cu_dn _
  rw [N72_5Fin.cone_cu (wp_ne _), h]
  congr 2
  linear_combination -v * Complex.I_sq

theorem lin_mono {ℓ : ℝ → ℂ} {T S : ℝ} (h : N72_0Fin.Loc.Lin ℓ T) (hS : S ≤ T) : N72_0Fin.Loc.Lin ℓ S :=
  ⟨h.cont.mono (Iic_subset_Iic.2 hS), h.inj.mono (Iic_subset_Iic.2 hS), h.low⟩

theorem lin_congr {ℓ ℓ' : ℝ → ℂ} {T : ℝ} (h : N72_0Fin.Loc.Lin ℓ T) (e : ∀ t ≤ T, ℓ' t = ℓ t) : N72_0Fin.Loc.Lin ℓ' T :=
  ⟨h.cont.congr e, h.inj.congr fun t ht => (e t ht).symm, h.low.congr' (by filter_upwards [Iic_mem_atBot T] with t ht; exact congrArg Complex.re (e t ht).symm)⟩

/-- An arc and the same arc one sheet higher have the same projection. -/
theorem proj_turn {ℓ ℓ' : ℝ → ℂ} {S T : ℝ} (h : N72_0Fin.Loc.Lin ℓ T) (h' : N72_0Fin.Loc.Lin ℓ' T) (hS : S ≤ T) (e : ∀ t, ℓ' t = ℓ t + fullTurn * Complex.I)
    (hc : ContinuousOn (fun u => coneProjection (arcFun ℓ S u)) (Icc 0 1)) (hc' : ContinuousOn (fun u => coneProjection (arcFun ℓ' S u)) (Icc 0 1)) :
    (rayArc ℓ' S).map coneProjection = (rayArc ℓ S).map coneProjection := by
  unfold rayArc
  rw [N62_7Fin.map_ofFun (arc_cont h' hS) hc', N62_7Fin.map_ofFun (arc_cont h hS) hc]
  refine N5_2.ofFun_congr fun u hu => ?_
  unfold arcFun
  split_ifs with h1
  · rfl
  · rw [cone_wp, cone_wp, e, Complex.exp_add]
    have h2 : Complex.exp (fullTurn * Complex.I) = 1 := by unfold fullTurn; push_cast; exact Complex.exp_two_pi_mul_I
    rw [h2, mul_one]

/-- The projection is continuous along an arc with which a bank begins. -/
theorem proj_cont (h : shape p x Z) {s : Side} {ℓ : ℝ → ℂ} {S T : ℝ} (hl : N72_0Fin.Loc.Lin ℓ T) (hS : S ≤ T) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (e : (Z s).part 0 v = rayArc ℓ S) : ContinuousOn (fun u => coneProjection (arcFun ℓ S u)) (Icc 0 1) := by
  refine (N72_6Fin.Lcl.arm_on (N72_6Fin.Lcl.arm_of h s)).comp (arc_cont hl hS) fun u hu => ?_
  have h1 : arcFun ℓ S u ∈ (rayArc ℓ S).trace := by unfold rayArc; rw [N5_2.trace_ofFun (arc_cont hl hS)]; exact ⟨u, hu, rfl⟩
  rw [← e, N15_1.trace_part _ le_rfl hv.1.le hv.2.le] at h1
  exact image_mono (Icc_subset_Icc le_rfl hv.2.le) h1

/-- **The common start.** -/
theorem common_start (h : shape p x Z) (hst : Starts p x Z) {c : (n : ℕ) → Side → Fld (N72_0Fin.Vis.sO n) → N22_1Fin.RayPath} (hc : Fair c) (hx : Read p c x)
    (e : ∀ t, (N72_0Fin.sourceLine p (Side.left.θ+π) x).pos t = (N72_0Fin.sourceLine p (Side.right.θ+π) x).pos t + fullTurn * Complex.I) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1, ((Z .left).part 0 t).map coneProjection = ((Z .right).part 0 v).map coneProjection := by
  have hl : ∀ s : Side, ∃ T, N72_0Fin.Loc.Lin (N72_0Fin.sourceLine p (s.θ+π) x).pos T := fun s => by
    refine ⟨_, lin_congr (hc 0 s (restrictField (N72_0Fin.Vis.sO 0) (-x.2))) fun t ht => (hx 0 s t ht).2⟩
  obtain ⟨T₁, h1⟩ := hl .left
  obtain ⟨T₂, h2⟩ := hl .right
  obtain ⟨S, ⟨t, ht, e1⟩, ⟨v, hv, e2⟩, hS⟩ := ((hst .left).and ((hst .right).and (Iic_mem_atBot (min T₁ T₂)))).exists
  have hS : S ≤ min T₁ T₂ := hS
  refine ⟨t, ht, v, hv, ?_⟩
  rw [e1, e2]
  exact proj_turn (lin_mono h2 (min_le_right T₁ T₂)) (lin_mono h1 (min_le_left T₁ T₂)) hS e (proj_cont h h2 (hS.trans (min_le_right _ _)) hv e2)
    (proj_cont h h1 (hS.trans (min_le_left _ _)) ht e1)

/-- **The fourth clause of the text.** -/
theorem common_ae (hp : p.good) (hr : p.r = p.a₀) (hS : ∀ᵐ x ∂markedLaw p, shape p x (banks p x)) (hst : ∀ᵐ x ∂markedLaw p, Starts p x (banks p x)) :
    ∀ᵐ x ∂markedLaw p, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
      ((banks p x .left).part 0 t).map coneProjection = ((banks p x .right).part 0 v).map coneProjection := by
  obtain ⟨c, hc, hx⟩ := N72_8Fin.read_ae hp hr.ge
  have e : Side.left.θ + π = (Side.right.θ + π) + π := by show -(-1 : ℝ) * π / 2 + π = (-(1 : ℝ) * π / 2 + π) + π; ring
  filter_upwards [hS, hst, hx, line_turn hp hr (Side.right.θ + π)] with x h1 h2 h3 h4
  rw [← e] at h4
  exact common_start h1 h2 hc h3 h4

/-- **The last clause of the text.** -/
theorem backs (h : shape p x Z) (s : Side) : BackwardsOn (p.lift x) (Z s) := (N47_2Fin.pre_of_ordered (N72_8Fin.Bd.of_shape h).ord).back s

end IGBlueprint.Lib.N72_1Fin
