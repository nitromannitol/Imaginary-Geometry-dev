import IGBlueprint.Lib.N72_8FinTsrClr
import IGBlueprint.Lib.N72_8FinInn
import IGBlueprint.Lib.N72_8FinRun

/-!
# Node 72.8, `SeenReal`: smaller rides, and the constant

`RealRide.shrink`: a ride on a smaller half disc. `runs_clear`: a clear walk is a run with the constant `0`, if one point is left out. `const_zero`: the constant of a run through an inner time
at which the curve has a clear walk is `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

theorem FullS.inter {k : ℝ} {E E' : Set StS} (h : FullS k E) (h' : FullS k E') : FullS k (E ∩ E') :=
  ⟨h.1.inter h'.1, fun w hw => (h.2 w hw).and (h'.2 w hw)⟩

/-- **A smaller half disc.** -/
theorem RealRide.shrink {k : ℝ} {W : Window} {g : Fld W} {A : ℝ → ℂ} {t : ℝ} {w : Word} {X : Stage} {h : HField} {Φ : ℂ → ℂ} {a : ℂ → ℝ} {a₀ x₀ ρ ε : ℝ} {κ : ℝ → ℝ}
    (R : RealRide k g A t w X h Φ a a₀ x₀ ρ ε κ) {ρ' : ℝ} (h0 : 0 < ρ') (hle : ρ' ≤ ρ) : ∃ ε', RealRide k g A t w X h Φ a a₀ x₀ ρ' ε' κ := by
  have hb : ball (x₀ : ℂ) ρ' ⊆ ball (x₀ : ℂ) ρ := ball_subset_ball hle
  have hH : H ∩ ball (x₀ : ℂ) ρ' ⊆ H ∩ ball (x₀ : ℂ) ρ := inter_subset_inter_right _ hb
  have hC : {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ' ⊆ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ := inter_subset_inter_right _ hb
  have op : ∀ ρ, IsOpen (H ∩ ball (x₀ : ℂ) ρ) := fun ρ => N59_2Fin.isOpen_uh.inter isOpen_ball
  have pp : ∀ ρ, points (win (H ∩ ball (x₀ : ℂ) ρ)) = H ∩ ball (x₀ : ℂ) ρ := fun ρ => (op ρ).interior_eq
  have hw : win (H ∩ ball (x₀ : ℂ) ρ') ≤ win (H ∩ ball (x₀ : ℂ) ρ) := by
    show points _ ⊆ points _; rw [pp, pp]; exact hH
  have hw' : win (H ∩ ball (x₀ : ℂ) ρ) ≤ hWin := by show points _ ⊆ H; rw [pp]; exact inter_subset_left
  have hO : IsOpen (pt '' ball (x₀ : ℂ) ρ') := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have c1 : ContinuousAt (fun o => X.path.run (κ o)) t := (N17_2Window.continuous_run _).continuousAt.comp (R.clk.continuousAt (Icc_mem_nhds (by linarith [R.eps]) (by linarith [R.eps])))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (c1.eventually (hO.mem_nhds (show X.path.run (κ t) ∈ pt '' ball (x₀ : ℂ) ρ' by rw [R.at_]; exact ⟨_, mem_ball_self h0, rfl⟩)))
  have e1 := min_le_left (δ / 2) ε
  have e2 := min_le_right (δ / 2) ε
  have e3 : 0 < min (δ / 2) ε := lt_min (half_pos hδ) R.eps
  have hI : Icc (t - min (δ / 2) ε) (t + min (δ / 2) ε) ⊆ Icc (t - ε) (t + ε) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨min (δ / 2) ε, h0, e3, hle.trans_lt R.root, R.cont.mono hC, R.inj.mono hC, R.diff.mono hH, R.maps.mono_left hH, (⟨R.lift.1.mono hH, fun z hz => R.lift.2 z (hH hz)⟩ : Lift _ _ _),
    fun x hx => R.real x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, R.clk.mono hI, R.mono.mono hI, R.mem.mono_left hI, R.at_, fun o ho => ?_⟩
  · have h2 := congrArg (restrictField (win (H ∩ ball (x₀ : ℂ) ρ'))) R.fld
    rw [N21_2.restrictField_trans hw hw'] at h2
    rw [h2]
    exact N21_2.restrictField_pullAdd hw (by rw [pp]; exact R.diff) (by rw [pp]; exact R.inj.mono (inter_subset_inter_left _ fun z hz => le_of_lt (show 0 < z.im from hz))) (by rw [pp]; exact R.maps)
      (by rw [pp]; exact continuousOn_const.mul R.lift.1) g
  · obtain ⟨z, z1, z2, z3⟩ := R.run o (hI ho)
    obtain ⟨z', h3, h4⟩ := h1 o (by rw [Real.ball_eq_Ioo]; constructor <;> linarith [ho.1, ho.2])
    have : z' = z := OnePoint.coe_injective (h4.trans z2)
    exact ⟨z, ⟨z1.1, this ▸ h3⟩, z2, z3⟩

/-- The walks which stay in the closed half-plane. -/
def tameT (k : ℝ) : WalkTests := fun b u => {G | (Outward.result k b u G).state.past.trace ⊆ closure half}

theorem tameT_full {k : ℝ} (hk : flowing k) : Full k (tameT k) := fun b u hb hu ha => by
  filter_upwards [N42_1Fin.ae_path hk hb hu ha] with G P
  show (Outward.result k b u G).state.past.trace ⊆ closure half
  rw [N42_1Fin.result_eq hk hu.2.2 P]
  exact (P.st _).tame.sub

variable {p : ConeProfile} {x : DiskPair} {X : Curve} {S S₀ : WalkTests} {θ l r l' r' m t : ℝ}

/-- **A clear walk is a run with the constant `0`**, over each open set of the half-plane which misses one point. -/
theorem runs_clear (hS : ∀ b u, S b u ⊆ tameT (dual p.K) b u) (h : N72_6Fin.Clear p S x θ X l r) :
    ∃ P : Sph, ∀ D : Region, D ⊆ half → P ∉ D → Inn.Runs 0 univ univ D p S x θ X l r := by
  obtain ⟨U, f, a, b, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, -, -, p8, p9, p10, p11, p12, n, hn, p13, c, hc, q, hq, w, hw, p14, p15, p16, p17⟩ := h
  refine ⟨f pole, fun D hD hP => ⟨U, f, a, b, u, O, V, G, p1, p2, p3, subset_univ _, p4, p5, p6, p7, p9, subset_univ _, p10, p11, by rw [N25_2Pin.shift_zero]; exact p12, n, hn, p13,
    c, hc, q, hq, w, hw, p14, p15, p16, fun v hv h1 => ?_, p17⟩⟩
  have hq0 : 0 ≤ q := hc.1.trans hq.1
  have h2 : (Outward.result (dual p.K) b u G).state.past.run v ∈ O := p15 (by
    rw [N60_4Fin.part_tr _ hq0 hw.1 hw.2]; exact ⟨v, hv, rfl⟩)
  have h3 := hS b u p11 ⟨v, ⟨hq0.trans hv.1, hv.2.trans hw.2⟩, rfl⟩
  rcases N7_3Fin.closed_cases h3 with h4 | h4 | ⟨y, h4⟩
  · exact h4
  · rw [h4] at h1; exact absurd h1 hP
  · rw [h4] at h1 h2
    have h5 := p8 y h2
    rw [N1_1.isOpen_half.frontier_eq] at h5
    exact absurd (hD h1) h5.2

/-- **The constant is `0`.** -/
theorem const_zero (hU : Inn.Uq p S₀) (hX : X.Simple) (hXh : halfChord X) {I : Region} (hI : IsOpen I) (hIh : I ⊆ half) (hl : 0 < l) (hr : r < 1)
    (h1 : ∀ D : Region, D ⊆ half → Inn.Runs m univ univ D p S₀ x θ X l r) (ht : t ∈ Ioo l r) (hXt : X.run t ∈ I) (hl' : l' ∈ Ioo 0 t) (hr' : r' ∈ Ioo t 1)
    (hS : ∀ b u, S b u ⊆ S₀ b u) (hS' : ∀ b u, S b u ⊆ tameT (dual p.K) b u) (h2 : N72_6Fin.Clear p S x θ X l' r') : m = 0 := by
  obtain ⟨P, h3⟩ := runs_clear hS' h2
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (((N17_2Window.continuous_run X).continuousAt.eventually (hI.mem_nhds hXt)).and
    (show ∀ᶠ o in 𝓝 t, o ∈ Ioo l r ∧ o ∈ Ioo l' r' from inter_mem (Ioo_mem_nhds ht.1 ht.2) (Ioo_mem_nhds hl'.2 hr'.1)))
  obtain ⟨o, ho, hP⟩ : ∃ o ∈ ball t δ, X.run o ≠ P := by
    by_contra hn
    push Not at hn
    have m0 : t ∈ ball t δ := mem_ball_self hδ
    have m1 : t + δ / 2 ∈ ball t δ := by rw [Real.ball_eq_Ioo]; constructor <;> linarith
    have cc : ∀ o ∈ ball t δ, o ∈ Icc (0 : ℝ) 1 := fun o ho => ⟨by linarith [(h4 o ho).2.1.1], by linarith [(h4 o ho).2.1.2]⟩
    have := hX (cc _ m0) (cc _ m1) ((hn _ m0).trans (hn _ m1).symm)
    linarith
  obtain ⟨o1, o2, o3⟩ := h4 o ho
  have hD : I \ {P} ⊆ half := sdiff_subset.trans hIh
  exact hU x X hX hXh θ (I \ {P}) (hI.sdiff isClosed_singleton) hD m 0 l r l' r' ⟨hl, by linarith [ht.1, ht.2]⟩ ⟨ht.1.trans ht.2, hr⟩ ⟨hl'.1, by linarith [hl'.2, hr'.1, hr'.2]⟩
    ⟨hl'.2.trans hr'.1, hr'.2⟩ (h1 _ hD) ((h3 _ hD fun h => h.2 rfl).mono subset_rfl subset_rfl hS) o o2 o3 ⟨o1, hP⟩

end IGBlueprint.Lib.N72_8Fin.Tsn
