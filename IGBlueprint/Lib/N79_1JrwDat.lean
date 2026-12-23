import IGBlueprint.Lib.N79_1JrwEdg
import IGBlueprint.Lib.N79_1StyWin
import IGBlueprint.Lib.N79_1FedJrtJoi

/-!
# `JoinRootAt` of node 79.1: the data at the contact, for either line

`data_atS`, `good_edgeS`: `N79_1FedJrt.data_at`, `N79_1FedJrt.good_edge` for the line `j`. Same proofs; the data are those of the edge plus `pathAngle p j * χ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Jrw

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedTsd IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1Sty
open IGBlueprint.Lib.N79_1PosSta (jumps height_const edgeSteps_spec)
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {j : Bool}

/-- **A line starts only where the data are between the critical heights.** -/
theorem data_of_readyS (hp : p.good) {c ε y s : ℝ} {d : ℝ} (hd : ∀ z, |z - s| < d → I.leftHeight p z = I.leftHeight p s)
    (hε : 0 < ε) (h1 : |y - c| < ε) (h2 : |s - c| < ε) (h3 : 2 * ε < d) (hW : ((I.edgeSteps p c ε).word p.q (-y) (pathAngle p j)).ready) :
    |I.leftHeight p s + π * chi p.q / 2 + pathAngle p j * chi p.q| < lam p.q := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  have hy := abs_lt.1 h1
  have hs' := abs_lt.1 h2
  have hN : ∀ᶠ z in 𝓝 (-y), z ∉ (I.edgeSteps p c ε).changes → (I.edgeSteps p c ε).value z = I.leftHeight p s + π * chi p.q / 2 := by
    have hys : |y - s| < d := by rw [abs_lt]; constructor <;> linarith
    have h5 := abs_lt.1 hys
    filter_upwards [Ioo_mem_nhds (show -(c + 2 * ε) < -y by linarith) (show -y < -(c - 2 * ε) by linarith),
      Ioo_mem_nhds (show -(s + d) < -y by linarith) (show -y < -(s - d) by linarith)] with z g1 g2 g3
    rw [hval z g3, min_eq_right (by linarith [g1.1]), max_eq_right (by linarith [g1.2]),
      hd (-z) (by rw [abs_lt]; constructor <;> linarith [g2.1, g2.2])]
  have eL : N5_2Fin.limL (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limL hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have eR : N5_2Fin.limR (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limR hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have h6 := (N79_1Clo.ready_iff_lims hp.1.1 hv (-y) (pathAngle p j)).1 hW
  rw [eL, eR] at h6
  exact abs_lt.2 ⟨h6.2, h6.1⟩

variable {x : ℝ} {h : Fld I.window}

/-- **The data at a contact of a line of the edge** are between the critical heights. -/
theorem line_dataS (hp : p.good) (hh : LinesAt j p I x h) {c ε y : ℚ} (hO : OkAt j p I (mid I x) c ε y) {τ y₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hy : (I.edgeLine p j c ε y h).run τ = pt (y₀ * Complex.I)) (hj : y₀ ∉ jumps I) : |I.leftHeight p y₀ + π * chi p.q / 2 + pathAngle p j * chi p.q| < lam p.q := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.1 (height_const p I hj)
  obtain ⟨-, c', ε', y', h1, h2, h3, -⟩ := small_winS hh hO hτ hy (r := δ / 2) (by linarith)
  exact data_of_readyS hp (d := δ) (fun z hz => hd (by rw [Real.dist_eq]; exact hz)) (by exact_mod_cast h1.pos) h1.near h2
    (by linarith [abs_nonneg ((c':ℝ) - y₀)]) h1.ready

variable {A : Curve} {c ε y : ℚ} {a t τ : ℝ}

/-- The data of the half-plane at a height with data between the critical heights. -/
theorem good_edgeS {q : ℝ} (h0 : (0:ℝ) < ε) (hq : |q - c| < ε) (hj : q ∉ jumps I) (hd : |I.leftHeight p q + π * chi p.q / 2 + pathAngle p j * chi p.q| < lam p.q) :
    N79_1Cov.Good (stepsAt j p I c ε) p.q 0 (-q) := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  refine ⟨I.leftHeight p q + π * chi p.q / 2 + pathAngle p j * chi p.q, by rwa [zero_mul, add_zero], ?_⟩
  have h1 : Tendsto (fun z : ℝ => -z) (𝓝 (-q)) (𝓝 q) := by simpa using (continuous_neg (G := ℝ)).tendsto (-q)
  have h2 : ∀ᶠ z in 𝓝[≠] (-q), z ∉ (I.edgeSteps p c ε).changes := by
    have := ((I.edgeSteps p c ε).changes.finite_toSet.sdiff (t := {-q})).isClosed.isOpen_compl.mem_nhds (x := -q) (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with z h3 h4 h5
    exact h3 ⟨h5, h4⟩
  have hq' := abs_lt.1 hq
  filter_upwards [h2, nhdsWithin_le_nhds (h1.eventually (height_const p I hj)), nhdsWithin_le_nhds (h1.eventually (Ioo_mem_nhds (show (c:ℝ) - 2 * ε < q by linarith)
    (show q < c + 2 * ε by linarith)))] with z g1 g2 g3
  show (I.edgeSteps p c ε).value z + pathAngle p j * chi p.q = _
  rw [hval z g1, min_eq_right g3.2.le, max_eq_right g3.1.le, g2]

/-- **The data at the contact.** -/
theorem data_atS (hp : p.good) (hx : x ∈ Ioo 0 I.modulus) {M : ℝ} {d : ℂ} (gr : Graph M A d) (hA : A.Simple) (H : LinesAt j p I x h)
    (hin : InHalf c ε y (lineIn p I j c ε y (I.edgeField p h c ε))) (hR : AtRepeatAt j p I x h A c ε y a t τ)
    (w3 : ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I j A h u 0) (w4 : ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I)
    (w5 : ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
      (∀ u ∈ Ico a t, Hold p I j A h u 0) → hgtA A t ∉ jumps I → |I.leftHeight p (hgtA A t) + π * chi p.q / 2 + pathAngle p j * chi p.q| < lam p.q) :
    |I.leftHeight p (hgtA A t) + π * chi p.q / 2 + pathAngle p j * chi p.q| < lam p.q := by
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, hR.lt1.le⟩
  have hj := w4 t ⟨ht0, hR.lt1⟩ hR.base
  have hpt : ∀ u ∈ Icc (0:ℝ) 1, A.run u = pt (value (A.run u)) := fun u hu => by
    rw [← Graph.ext_mid hu]; exact (gr.pt_ext hu).symm
  have hb : ∀ u ∈ Icc (0:ℝ) 1, A.run u ∈ I.base → A.run u = pt ((hgtA A u : ℂ) * Complex.I) := fun u hu hbu => by
    obtain ⟨z, hz, e⟩ := hbu
    have e1 : value (A.run u) = z := by rw [← e]; rfl
    have hz0 : z.re = 0 := hz
    rw [← e, show hgtA A u = z.im by unfold hgtA; rw [e1]]
    exact congrArg pt (Complex.ext (by simp [hz0]) (by simp))
  have hEs := (edge_closedS hin).1
  rcases hR.time.2.lt_or_eq with hτ | hτ
  · exact line_dataS hp H hR.ok ⟨hR.time.1, hτ⟩ (hR.at_time.trans (hb t it hR.base)) hj
  -- the contact is the end of the line of the edge
  have hcA := N62_6Fin.run_c A
  have hvc : ContinuousAt (fun u => value (A.run u)) t := (value_cont hpt).continuousAt (Icc_mem_nhds ht0 hR.lt1)
  have hdo : IsOpen (N79_1Fed.disc c ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hne : A.run t ≠ (I.edgeLine p j c ε y h).run 0 := fun e => by
    rw [← hR.at_time, hτ] at e
    exact zero_ne_one (hEs ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ e).symm
  have hev : ∀ᶠ u in 𝓝 t, A.run u ∈ N79_1Fed.disc c ε ∧ A.run u ≠ (I.edgeLine p j c ε y h).run 0 ∧ I.leftHeight p (hgtA A u) = I.leftHeight p (hgtA A t) :=
    (hcA.continuousAt.eventually_mem (hdo.mem_nhds hR.near)).and ((hcA.continuousAt.eventually_ne hne).and
      (Tendsto.eventually (Complex.continuous_im.continuousAt.comp hvc) (height_const p I hj)))
  obtain ⟨η, hη, hηV⟩ := Metric.eventually_nhds_iff.1 hev
  set a' := max a (t - η / 2) with ha'
  have ha't : a' < t := max_lt hR.lt (by linarith)
  have ha0 : 0 < a' := hR.pos.trans_le (le_max_left _ _)
  have hV : ∀ u ∈ Icc a' t, _ := fun u hu => hηV (y := u) (by
    rw [Real.dist_eq, abs_lt]; have := (le_max_right a (t - η/2)).trans hu.1; constructor <;> linarith [hu.2])
  have hcase : ∀ u ∈ Icc a' t, A.run u ∈ I.strip ∨ A.run u ∈ I.base := fun u hu => by
    have iu : u ∈ Icc (0:ℝ) 1 := ⟨ha0.le.trans hu.1, hu.2.trans hR.lt1.le⟩
    have h0 : 0 ≤ (value (A.run u)).re := by rw [← Graph.ext_mid iu]; exact gr.re_nonneg iu.1
    obtain ⟨w, hw, e⟩ := (hV u hu).1
    have e1 : value (A.run u) = w := by rw [← e]; rfl
    rw [e1] at h0
    rcases h0.lt_or_eq with h1 | h1
    · left
      rw [← e]
      refine ⟨w, ⟨h1, ?_⟩, rfl⟩
      have h2 := (Complex.abs_re_le_norm (w - (c:ℂ) * Complex.I)).trans_lt (mem_ball_iff_norm.1 hw)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ratCast_re, Complex.I_re, mul_zero, Complex.ratCast_im, Complex.I_im, zero_mul, sub_self, sub_zero] at h2
      have h3 := hR.ok.lt
      unfold mid at h3
      linarith [le_abs_self w.re, hx.1, hx.2]
    · right; rw [← e]; exact ⟨w, h1.symm, rfl⟩
  by_cases hs : ∀ u ∈ Ico a' t, A.run u ∈ I.strip
  · exact w5 a' t ha0 ha't hR.lt1 hR.base hs (fun u hu => (hV u hu).1) (fun u hu => w3 u ⟨ha0.trans_le hu.1, hu.2⟩ (hs u hu)) hj
  · push Not at hs
    obtain ⟨u, hu, hus⟩ := hs
    have hu' := Ico_subset_Icc_self hu
    have hub := (hcase u hu').resolve_left hus
    have iu : u ∈ Icc (0:ℝ) 1 := ⟨ha0.le.trans hu.1, (hu.2.trans hR.lt1).le⟩
    obtain ⟨-, k2, k3⟩ := hV u hu'
    obtain ⟨p₀, hp₀, q₀, hq₀, e⟩ := hR.sub
    obtain ⟨s, hsI, hs⟩ : A.run u ∈ (I.edgeLine p j c ε y h).trace := by
      refine N67_1Fin.part_sub hp₀.1 hq₀.1 hq₀.2 ?_
      rw [e, N15_1.trace_part _ hR.pos.le hR.lt.le hR.lt1.le]
      exact ⟨u, ⟨(le_max_left _ _).trans hu.1, hu.2.le⟩, rfl⟩
    have hs0 : s ≠ 0 := fun e => k2 (by rw [← hs, e])
    have hs1 : s ≠ 1 := fun e => by
      rw [e, ← hτ, hR.at_time] at hs
      exact hu.2.ne' (hA it iu hs)
    rw [← k3]
    exact line_dataS hp H hR.ok ⟨lt_of_le_of_ne hsI.1 hs0.symm, lt_of_le_of_ne hsI.2 hs1⟩ (hs.trans (hb u iu hub)) (w4 u ⟨ha0.trans_le hu.1, hu.2.trans hR.lt1⟩ hub)

end IGBlueprint.Lib.N79_1Jrw
