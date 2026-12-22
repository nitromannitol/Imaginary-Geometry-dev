import IGBlueprint.Lib.N11_1FinDefs
import IGBlueprint.Lib.N4_6LaunchGeometry
import InteractingSLE.Spec.Supplement.R6RefPhase

/-! # Node 11.1, `PhaseOne`: the two launches near their genuine boundary points

* `contE`, `injE`: the launch with its boundary values is continuous and injective on the common domain.
* `conf`, `hext`: it reflects across every genuine boundary point.
* `exists_compact`: a compact set in the image is covered by the image of a compact set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinOne

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N4_6LaunchGeometry (closedValue)
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper.CA (schwarzReflect)
open QuantumZipper (Hbar)

variable {k : ℝ} {s : Twin} {t : Bool}

theorem mem_cl {z : ℂ} (hz : 0 ≤ z.im) : z ∈ closure QuantumZipper.H := by
  rw [InteractingSLE.closure_H]; exact hz

theorem image_nhds {U : Set ℂ} {F : ℂ → ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ F U)
    (hi : InjOn F U) {z : ℂ} {r : ℝ} (hr : 0 < r) (hb : closedBall z r ⊆ U) :
    F '' closedBall z r ∈ 𝓝 (F z) := by
  have h := QuantumZipper.CA.isOpen_image_of_injOn hU hd hi (isOpen_ball (x := z) (ε := r))
    (ball_subset_closedBall.trans hb)
  exact mem_of_superset (h.mem_nhds ⟨z, mem_ball_self hr, rfl⟩) (image_mono ball_subset_closedBall)

theorem E_up {z : ℂ} (hz : 0 < z.im) : s.E t z = s.f t z := ite_eq_left hz

theorem E_real (x : ℝ) : s.E t (x : ℂ) = ((s.b t x : ℝ) : ℂ) := by
  unfold Twin.E
  rw [ite_eq_right (by simp), ofReal_re]

theorem dom_cases {z : ℂ} (hz : z ∈ s.dom) : 0 < z.im ∨ ∃ x ∈ s.G, z = (x : ℂ) := by
  rcases hz with h | ⟨x, hx, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hx, rfl⟩

theorem dom_im {z : ℂ} (hz : z ∈ s.dom) : 0 ≤ z.im := by
  rcases dom_cases hz with h | ⟨x, -, rfl⟩
  · exact h.le
  · simp

theorem mem_dom_of {z : ℂ} (h0 : 0 ≤ z.im) (h : z.im = 0 → z.re ∈ s.G) : z ∈ s.dom := by
  rcases h0.eq_or_lt with e | e
  · exact Or.inr ⟨z.re, h e.symm, Complex.ext (by simp) (by simp [e])⟩
  · exact Or.inl e

theorem E_im_pos (h : s.Ok k) {z : ℂ} (hz : 0 < z.im) : 0 < (s.E t z).im := by
  rw [E_up hz]; exact h.maps t hz

theorem E_im_nonneg (h : s.Ok k) {z : ℂ} (hz : z ∈ s.dom) : 0 ≤ (s.E t z).im := by
  rcases dom_cases hz with e | ⟨x, -, rfl⟩
  · exact (E_im_pos h e).le
  · rw [E_real]; simp

theorem E_lim (h : s.Ok k) {z : ℂ} (hz : z ∈ s.dom) :
    Tendsto (s.f t) (𝓝[QuantumZipper.H] z) (𝓝 (s.E t z)) := by
  rcases dom_cases hz with e | ⟨x, hx, rfl⟩
  · rw [E_up e]
    exact ((h.diff t).continuousOn z e : ContinuousWithinAt (s.f t) QuantumZipper.H z)
  · rw [E_real]; exact h.ext t x hx

theorem closed_eq (h : s.Ok k) {z : ℂ} (hz : z ∈ s.dom) : closedValue (s.f t) z = s.E t z := by
  unfold closedValue
  split_ifs with e
  · exact (E_up e).symm
  · haveI : (𝓝[QuantumZipper.H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (mem_cl (dom_im hz))
    exact (E_lim h hz).limUnder_eq

theorem contE (h : s.Ok k) : ContinuousOn (s.E t) s.dom := by
  have h1 := continuousOn_extendFrom (A := QuantumZipper.H) (B := s.dom) (f := s.f t)
    (fun z hz => mem_cl (dom_im hz)) fun z hz => ⟨_, E_lim h hz⟩
  exact h1.congr fun z hz => (extendFrom_eq (mem_cl (dom_im hz)) (E_lim h hz)).symm

theorem injE (h : s.Ok k) : InjOn (s.E t) s.dom := by
  intro z hz u hu he
  rcases dom_cases hz with e | ⟨x, hx, rfl⟩ <;> rcases dom_cases hu with e' | ⟨y, hy, rfl⟩
  · rw [E_up e, E_up e'] at he
    exact h.inj t e e' he
  · have := E_im_pos (t := t) h e
    rw [he, E_real] at this
    simp at this
  · have := E_im_pos (t := t) h e'
    rw [← he, E_real] at this
    simp at this
  · rw [E_real, E_real] at he
    rw [(h.mono t).injOn hx hy (ofReal_injective he)]

/-- The launch reflects across every genuine boundary point. -/
theorem conf (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) : ∃ r > 0,
    (∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → z ∈ s.dom) ∧ IsRealBoundaryConformal (s.E t) x r := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 h.op x hx
  have hd : ∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → z ∈ s.dom := fun z hz h0 =>
    mem_dom_of h0 fun _ => hb (by
      rw [mem_ball, Real.dist_eq]
      rw [mem_ball, dist_eq_norm] at hz
      exact lt_of_le_of_lt (by simpa using abs_re_le_norm (z - x)) hz)
  refine ⟨r, hr, hd, ?_, ?_, fun z hz h0 => ?_, fun z hz => E_im_pos h hz.1, fun z hz u hu he => ?_⟩
  · exact ((h.diff t).mono inter_subset_left).congr fun z hz => E_up hz.1
  · exact (contE h).mono fun z hz => hd z hz.2 hz.1
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [e, E_real]; simp
  · exact injE h (Or.inl hz.1) (Or.inl hu.1) he

theorem hext (h : s.Ok k) {x : ℝ} (hx : x ∈ s.G) : ∃ δ > 0, ∃ G : ℂ → ℂ,
    DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧ EqOn G (s.f t) (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧
      InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H) := by
  obtain ⟨r, hr, -, hc⟩ := conf (t := t) h hx
  refine ⟨r, hr, schwarzReflect (s.E t), hc.differentiableOn_schwarzReflect, fun z hz => ?_,
    fun z hz => (hc.im_schwarzReflect hz).2.1, fun z hz => (hc.im_schwarzReflect hz.1).1 hz.2,
    hc.injOn_schwarzReflect.mono inter_subset_left⟩
  have h0 : 0 < z.im := hz.2
  unfold schwarzReflect
  rw [ite_eq_left h0.le, E_up h0]

/-- The image of a small compact set covers a neighborhood in the closed half-plane. -/
theorem local_cover (h : s.Ok k) {z : ℂ} (hz : z ∈ s.dom) : ∃ K, IsCompact K ∧ K ⊆ s.dom ∧
    ∃ U ∈ 𝓝 (s.E t z), U ∩ Hbar ⊆ s.E t '' K := by
  rcases dom_cases hz with e | ⟨x, hx, rfl⟩
  · obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.1 (QuantumZipper.isOpen_H.mem_nhds e)
    refine ⟨closedBall z r, isCompact_closedBall _ _, fun u hu => Or.inl (hb hu), _, ?_, inter_subset_left⟩
    have h2 := image_nhds QuantumZipper.isOpen_H (h.diff t) (h.inj t) hr hb
    have h3 : s.E t '' closedBall z r = s.f t '' closedBall z r := image_congr fun u hu => E_up (hb hu)
    rw [h3, E_up e]
    exact h2
  · obtain ⟨r, hr, hd, hc⟩ := conf (t := t) h hx
    have hr2 : 0 < r / 2 := by linarith
    have hsub : closedBall (x : ℂ) (r / 2) ⊆ ball (x : ℂ) r := closedBall_subset_ball (by linarith)
    refine ⟨closedBall (x : ℂ) (r / 2) ∩ Hbar,
      (isCompact_closedBall _ _).inter_right QuantumZipper.isClosed_Hbar,
      fun u hu => hd u (hsub hu.1) hu.2, schwarzReflect (s.E t) '' closedBall (x : ℂ) (r / 2), ?_, ?_⟩
    · have h2 := image_nhds isOpen_ball hc.differentiableOn_schwarzReflect
        hc.injOn_schwarzReflect hr2 hsub
      have h3 : schwarzReflect (s.E t) (x : ℂ) = s.E t x := by
        unfold schwarzReflect
        rw [ite_eq_left (by simp)]
      rwa [h3] at h2
    · rintro _ ⟨⟨u, hu, rfl⟩, hp⟩
      have h0 : 0 ≤ u.im := by
        by_contra hn
        have := (hc.im_schwarzReflect (hsub hu)).2.2 (not_le.1 hn)
        exact absurd (show 0 ≤ (schwarzReflect (s.E t) u).im from hp) (not_le.2 this)
      refine ⟨u, ⟨hu, h0⟩, ?_⟩
      unfold schwarzReflect
      rw [ite_eq_left h0]

/-- A compact set in the image is covered by the image of a compact set. -/
theorem exists_compact (h : s.Ok k) {T : Set ℂ} (hT : IsCompact T) (hs : T ⊆ s.E t '' s.dom) :
    ∃ K, IsCompact K ∧ K ⊆ s.dom ∧ T ⊆ s.E t '' K := by
  have hH : T ⊆ Hbar := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := hs hy
    exact E_im_nonneg h hz
  have main : ∃ K, IsCompact K ∧ K ⊆ s.dom ∧ T ∩ Hbar ⊆ s.E t '' K := by
    refine hT.induction_on (p := fun A => ∃ K, IsCompact K ∧ K ⊆ s.dom ∧ A ∩ Hbar ⊆ s.E t '' K)
      ⟨∅, isCompact_empty, empty_subset _, by simp⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨K, h1, h2, h3⟩
      exact ⟨K, h1, h2, (inter_subset_inter_left _ hAB).trans h3⟩
    · rintro A B ⟨K, h1, h2, h3⟩ ⟨K', h1', h2', h3'⟩
      refine ⟨K ∪ K', h1.union h1', union_subset h2 h2', ?_⟩
      rintro y ⟨hy | hy, hy'⟩
      · exact image_mono subset_union_left (h3 ⟨hy, hy'⟩)
      · exact image_mono subset_union_right (h3' ⟨hy, hy'⟩)
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := hs hy
      obtain ⟨K, h1, h2, U, hU, h3⟩ := local_cover (t := t) h hz
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, K, h1, h2, h3⟩
  obtain ⟨K, h1, h2, h3⟩ := main
  exact ⟨K, h1, h2, fun y hy => h3 ⟨hy, hH hy⟩⟩

end IGBlueprint.Lib.N11_1FinOne
