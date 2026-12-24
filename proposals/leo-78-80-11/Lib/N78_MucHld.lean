import IGBlueprint.Lib.N78_MucExt
import IGBlueprint.Lib.N79_1PosStaCut
import IGBlueprint.Lib.N79_1PosStaCht
import IGBlueprint.Lib.N79_1RulCht
import IGBlueprint.Lib.N79_1RulMovDsk

/-!
# Node 78.1: `held_measurable`

One chamber (or pocket), word and turn give a value on the whole image of the chamber, by one continuous formula in the chart; the map from the chart
to the plane is open. So the points with a value form an open set, the held value is continuous there and one constant elsewhere.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint
open IGBlueprint.E3
open IGBlueprint.Lib.N79_1PosSta (E chart_pt chart_diff chart_inj)
open IGBlueprint.Lib.N78_Mua (HeldUnique)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- The value where there is none. -/
def nov : ℝ := Classical.epsilon fun _ : ℝ => False

theorem held_none {x : ℂ} (h : ¬ ∃ y, HeldValueAt p I A second x y) : heldValue p I A second x = nov := by
  have e : HeldValueAt p I A second x = fun _ => False := by
    funext y; exact propext ⟨fun h1 => h ⟨y, h1⟩, False.elim⟩
  show Classical.epsilon _ = _
  rw [e]; rfl

/-- At each point the held mean of this path has at most one value (`HeldUnique p` for one path). -/
def OneValue (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) : Prop :=
  ∀ (x : ℂ) (y y' : ℝ), HeldValueAt p I A second x y → HeldValueAt p I A second x y' → y = y'

theorem held_eq (hU : OneValue p I A second) {x : ℂ} {y : ℝ} (h : HeldValueAt p I A second x y) :
    heldValue p I A second x = y :=
  hU x _ _ (Classical.epsilon_spec ⟨y, h⟩) h

/-- The chart of a chamber in the strip, with the region written in the plane. -/
theorem cht (hD : D.marked) (hs : D.U ⊆ I.strip) : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave ∧ pt ⁻¹' D.U ⊆ I.openStrip := by
  have h : pt '' (pt ⁻¹' D.U) = D.U := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨w, -, rfl⟩ := hs hx; exact ⟨w, rfl⟩
  refine ⟨by rw [h]; exact (N79_1Rul.chart_strip hD).1, fun w hw => ?_⟩
  obtain ⟨v, hv, e⟩ := hs hw
  rwa [← OnePoint.coe_injective e]

theorem strip_open (I : AnnularCut) : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

/-- The covering of the region by the strip is an open map. -/
theorem cov_open (hI : I.marked) {O : Set ℂ} (hO : IsOpen O) (hs : O ⊆ I.openStrip) : IsOpen (E I '' O) := by
  obtain ⟨m1, m2, m3⟩ := N79_1PosSta.map_facts hI
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hinj : InjOn (E I) (O ∩ ball w 1) := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := m2 a (hs ha.1) b (hs hb.1) hab
    have h3 : ‖b - a‖ < 2 := by
      have a1 := mem_ball.1 ha.2; have a2 := mem_ball.1 hb.2
      rw [← dist_eq_norm]
      have := dist_triangle_right b a w
      linarith
    have h4 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h5 : j = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have := Real.pi_gt_three
      rw [h4] at h3; nlinarith
    rw [hj, h5]; simp
  have h1 := (N79_1Cut.isOpen_image_and_inverse (hO.inter isOpen_ball) (m1.mono (inter_subset_left.trans hs)) hinj).1
  exact mem_of_superset (h1.mem_nhds ⟨w, ⟨hw, mem_ball_self one_pos⟩, rfl⟩) (image_mono inter_subset_left)

/-- The formula of one chamber in its chart. -/
def frm (p : PairParameters) (I : AnnularCut) (D : Chamber) (v : Word) (τ : ℂ → ℝ) (c : ℝ) (ζ : ℂ) : ℝ :=
  v.mean p.q ζ + chi p.q * τ ζ - c + AnnularCut.γ p * I.edgeExt (localCoord D.chart ζ)

theorem frm_cont (hI : I.marked) (hD : D.marked) (hs : D.U ⊆ I.strip) (v : Word) {τ : ℂ → ℝ} (hτ : ContinuousOn τ H) (c : ℝ) :
    ContinuousOn (frm p I D v τ c) H := by
  obtain ⟨hc, hO⟩ := cht hD hs
  have h1 : ContinuousOn (v.mean p.q) H := fun z hz => ((N37_3.mean_spec p.q v).1 z hz).1.continuousAt.continuousWithinAt
  have h2 : ContinuousOn (fun ζ => I.edgeExt (localCoord D.chart ζ)) H :=
    (ext_cont hI).comp (chart_diff hc).continuousOn fun ζ hζ => (hO (chart_pt hc hζ).1).2
  exact ((h1.add (continuousOn_const.mul hτ)).sub continuousOn_const).add (continuousOn_const.mul h2)

/-- Every value has one chamber or pocket, one word, one turn and one constant which give values on the whole chart. -/
theorem datum {x : ℂ} {y : ℝ} (h : HeldValueAt p I A second x y) : ∃ (D : Chamber) (v : Word) (τ : ℂ → ℝ) (c : ℝ), D.marked ∧ D.U ⊆ I.strip ∧
    ContinuousOn τ H ∧ (∃ ζ ∈ H, E I (localCoord D.chart ζ) = x) ∧
    ∀ ζ ∈ H, HeldValueAt p I A second (E I (localCoord D.chart ζ)) (frm p I D v τ c ζ) := by
  rcases h with ⟨D, hD, v, hv, τ, hτ, ζ, hζ, w, e1, e2, -⟩ | ⟨hs, right, D, hD, τ, hτ, ζ, hζ, w, e1, e2, -⟩
  · have hS : D.U ⊆ I.strip := N79_1RulMov.disk_sub hD
    obtain ⟨hc, hO⟩ := cht hD.2.1 hS
    have hL : ContinuousOn τ H := by
      rcases hτ with h | h | h
      · exact h.1.1
      · exact h.2.1.1
      · exact h.2.2.1.1
    refine ⟨D, v, τ, if second then p.d else 0, hD.2.1, hS, hL, ⟨ζ, hζ, ?_⟩, fun ξ hξ => ?_⟩
    · have h3 : localCoord D.chart ζ = w := OnePoint.coe_injective ((chart_pt hc hζ).2.symm.trans e1.symm)
      rw [h3]; exact e2
    · exact Or.inl ⟨D, hD, v, hv, τ, hτ, ξ, hξ, _, (chart_pt hc hξ).2.symm, rfl, rfl⟩
  · have hS : D.U ⊆ I.strip := by
      obtain ⟨y, -, h2⟩ := hD.1
      rw [h2]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
    obtain ⟨hc, hO⟩ := cht hD.2.1 hS
    refine ⟨D, pocketWord p right, τ, pocketShift p right, hD.2.1, hS, hτ.1.1, ⟨ζ, hζ, ?_⟩, fun ξ hξ => ?_⟩
    · have h3 : localCoord D.chart ζ = w := OnePoint.coe_injective ((chart_pt hc hζ).2.symm.trans e1.symm)
      rw [h3]; exact e2
    · exact Or.inr ⟨hs, right, D, hD, τ, hτ, ξ, hξ, _, (chart_pt hc hξ).2.symm, rfl, rfl⟩

/-- The points with a value are open and the held value is continuous there. -/
theorem held_near (hU : OneValue p I A second) (hI : I.marked) {x : ℂ} {y : ℝ} (h : HeldValueAt p I A second x y) :
    {x | ∃ y, HeldValueAt p I A second x y} ∈ 𝓝 x ∧ ContinuousAt (heldValue p I A second) x := by
  obtain ⟨D, v, τ, c, hD, hS, hτ, ⟨ζ, hζ, rfl⟩, h1⟩ := datum h
  obtain ⟨hc, hO⟩ := cht hD hS
  have key : ∀ N ∈ 𝓝 ζ, (fun ζ => E I (localCoord D.chart ζ)) '' (N ∩ H) ∈ 𝓝 (E I (localCoord D.chart ζ)) := by
    intro N hN
    obtain ⟨N', hs, ho, hm⟩ := _root_.mem_nhds_iff.1 hN
    have h2 : IsOpen (N' ∩ H) := ho.inter QuantumZipper.isOpen_H
    have h3 := (N79_1Cut.isOpen_image_and_inverse h2 ((chart_diff hc).mono inter_subset_right) ((chart_inj hc).mono inter_subset_right)).1
    have h4 := cov_open hI h3 (by rintro _ ⟨a, ha, rfl⟩; exact hO (chart_pt hc ha.2).1)
    rw [image_image] at h4
    exact mem_of_superset (h4.mem_nhds ⟨ζ, ⟨hm, hζ⟩, rfl⟩) (image_mono (inter_subset_inter_left _ hs))
  constructor
  · refine mem_of_superset (key univ univ_mem) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨_, h1 ξ hξ.2⟩
  · intro V hV
    rw [held_eq hU (h1 ζ hζ)] at hV
    have h2 := ((frm_cont (p := p) hI hD hS v hτ c).continuousAt (QuantumZipper.isOpen_H.mem_nhds hζ)) hV
    show _ ⁻¹' V ∈ 𝓝 _
    refine mem_of_superset (key _ h2) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    show heldValue p I A second _ ∈ V
    rw [held_eq hU (h1 ξ hξ.2)]
    exact hξ.1

end IGBlueprint.Lib.N78_Muc

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Muc IGBlueprint.Lib.N78_Mua

/-- **`held_measurable`** for a held path with one value at each point. -/
theorem held_measurable_one {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} (hU : OneValue p I A second) (hI : I.marked) :
    Measurable (heldValue p I A second) ∧
      ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c := by
  set S : Set ℂ := {x | ∃ y, HeldValueAt p I A second x y} with hS
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun x ⟨y, h⟩ => (held_near hU hI h).1
  constructor
  · refine measurable_of_restrict_of_restrict_compl hSo.measurableSet ?_ ?_
    · exact (continuousOn_iff_continuous_domRestrict.1 (show ContinuousOn (heldValue p I A second) S from fun x hx =>
        (held_near hU hI hx.choose_spec).2.continuousWithinAt)).measurable
    · have e : Sᶜ.domRestrict (heldValue p I A second) = fun _ => nov := funext fun x => held_none x.2
      rw [e]; exact measurable_const
  · refine ⟨nov, fun x hx => held_none fun ⟨y, h⟩ => hx ?_⟩
    obtain ⟨D, v, τ, c, hD, hs, -, ⟨ζ, hζ, rfl⟩, -⟩ := datum h
    obtain ⟨hc, hO⟩ := cht hD hs
    exact ⟨_, hO (IGBlueprint.Lib.N79_1PosSta.chart_pt hc hζ).1, rfl⟩

/-- **`held_measurable`** of MeansFlowRoot.lean (43f34445, l. 769), from `HeldUnique p`. -/
theorem held_measurable_of (p : PairParameters) (hU : HeldUnique p) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : Measurable (heldValue p I A second) ∧
      ∃ c : ℝ, ∀ x ∉ (fun z => value (I.logPoint z)) '' I.openStrip, heldValue p I A second x = c :=
  held_measurable_one (hU I hI A second hA) hI

end IGBlueprint.E3
