import IGBlueprint.Lib.N40_3FinPerRev
import IGBlueprint.Lib.N40_3FinPerSlf

/-!
# Node 40.3: rays of a disc as passages

`in_of_co`: a path which comes into a visit together with a passage is matched with it there, for a suitable offset.
`ray_visit`: a fresh visit of a plane ray with a past in a window is a fresh visit of the ray of the disc.
`follows_of_germ`: near a fresh visit a passage follows a path on an interval.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N40_3Per
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N25_1Fin hiding Fits
open IGBlueprint.Lib.N40_3Fin hiding sd Rd
open IGBlueprint.Lib.N28_2FinPer

variable {a b c : Passage} {k s t v w : ℝ}

/-- **The offset can be chosen.** -/
theorem in_of_co (la : a.localArc s) (lb : b.localArc t) (h : Co (neg a.pos) (neg b.pos) (-s) (-t)) :
    ∃ d, InT ⟨a.I, a.pos, a.arg, d⟩ b k s t := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  have hu : -s < u := hu
  have h1 : Fol a.pos b.pos (-u) s fun r => -σ (-r) := by
    have h3 := fol_neg hσ
    have en : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
    rw [en, en, neg_neg] at h3
    exact h3
  set ς : ℝ → ℝ := fun r => -σ (-r) with hς
  have hs0 : ς s = t := by simp [hς, h0]
  have hsm : s ∈ Icc (-u) s := ⟨by linarith, le_rfl⟩
  obtain ⟨δ, hδ, hr⟩ := arg_rigid (a := a) (b := b) (σ := ς) la (by rw [hs0]; exact lb) h1.cont h1.mono h1.pos hsm
  set u' := max (-u) (s - δ) with hu'
  have hus : u' < s := max_lt (by linarith) (by linarith)
  have hsub : ∀ r ∈ Icc u' s, r ∈ Icc (-u) s ∩ Icc (s - δ) (s + δ) := fun r hr =>
    ⟨⟨(le_max_left _ _).trans hr.1, hr.2⟩, (le_max_right _ _).trans hr.1, by linarith [hr.2]⟩
  refine ⟨b.offset - chi k * (a.arg u' s - b.arg (ς u') (ς s)), u', hus, ς, hs0,
    (h1.mono' (le_max_left _ _) le_rfl).cont, (h1.mono' (le_max_left _ _) le_rfl).mono,
    (h1.mono' (le_max_left _ _) le_rfl).pos, fun x _ => Eventually.of_forall fun z z1 z2 z3 => ?_⟩
  have h2 := hr z ⟨hsub _ z1, hsub _ z2, z3⟩ (u', s) ⟨hsub _ ⟨le_rfl, hus.le⟩, hsub _ ⟨hus.le, le_rfl⟩, hus⟩
  show b.offset - chi k * _ + chi k * a.arg z.1 z.2 = b.offset + chi k * b.arg (ς z.1) (ς z.2)
  simp only at h2
  linear_combination chi k * h2

/-- Fresh visits are open. -/
theorem fresh_open (pc : IsPath c) (h : c.fresh w) : ∀ᶠ w' in 𝓝 w, c.fresh w' := by
  obtain ⟨d, hd, hI, hc, hi, -⟩ := h.1
  have h1 : c.pos w ∉ c.earlier (w - d) := by
    intro h1
    refine h.2.2 (Ioi (w - d)) (Ioi_mem_nhds (by linarith)) (closure_mono (image_mono fun x hx => ?_) h1)
    exact ⟨⟨hx.1, le_trans (mem_Iic.1 hx.2) (by linarith)⟩, fun h9 => absurd (mem_Ioi.1 h9) (not_lt.2 (mem_Iic.1 hx.2))⟩
  have h2 : ∀ᶠ w' in 𝓝 w, c.pos w' ∉ c.earlier (w - d) :=
    (localArc_cont h.1).eventually (isClosed_closure.isOpen_compl.mem_nhds h1)
  filter_upwards [h2, Ioo_mem_nhds (show w - d < w by linarith) (show w < w + d by linarith)] with w' h3 h4
  exact fresh_of pc h4.1 (hI ⟨le_rfl, by linarith⟩) (hI ⟨h4.1.le, h4.2.le⟩)
    (hi.mono (Icc_subset_Icc_right h4.2.le)) h3

theorem follows_of_germ (pc : IsPath c) (hI : a.I = univ) (hg : Germ a.pos c.pos s w) (hf : c.fresh w) :
    ∃ y₀ y₁ σ, s ∈ Ioo y₀ y₁ ∧ Follows a c y₀ y₁ σ := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := hg
  have hJ : Icc (s - ε) (s + ε) ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hcσ : Tendsto σ (𝓝 s) (𝓝 w) := by
    have := hσ.cont.continuousAt hJ
    rwa [ContinuousAt, h0] at this
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (hcσ.eventually (fresh_open pc hf))
  set d := min ε (η / 2) with hd
  have hd0 : 0 < d := lt_min hε (by linarith)
  have hsub : Icc (s - d) (s + d) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_left ε (η / 2)]) (by linarith [min_le_left ε (η / 2)])
  have hm := hσ.mono.mono hsub
  have hfr : ∀ r ∈ Icc (s - d) (s + d), c.fresh (σ r) := fun r hr => h1 (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_right ε (η / 2)])
  have himg : ∀ r ∈ Icc (σ (s - d)) (σ (s + d)), ∃ q ∈ Icc (s - d) (s + d), σ q = r := fun r hr =>
    intermediate_value_Icc (by linarith) (hσ.cont.mono hsub) hr
  refine ⟨s - d, s + d, σ, ⟨by linarith, by linarith⟩, by rw [hI]; exact subset_univ _, hσ.cont.mono hsub, hm,
    fun r hr => hσ.pos r (hsub hr), hm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith), fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := himg r hr; exact (hfr q hq).2.1.1
  · obtain ⟨q, hq, rfl⟩ := himg r hr; exact hfr q hq

variable {F : WPField (sd k).r → PlaneRay} {θ : ℝ} {z : ℂ} {hk : flowing k} {hG : PlaneGraph (sd k)}

/-- **A fresh visit of the plane ray in the disc.** -/
theorem ray_visit {V : Window} {f : Fld V} {γ : Ray} {g : PlaneField} (h : Pd hk hG θ z f γ)
    (h' : Rd hk hG F θ z g) {N : Window} (hNV : N ≤ V)
    (hN : fieldCongr (sd k).r (restrictField N f) (restrictField N g)) (hz : z ∈ points N)
    (hpast : ∀ q ≤ v, ln F θ z g q ∈ points N) (hf : Fr (ln F θ z g) v) :
    ∃ w, Germ (ln F θ z g) (Passage.ray V z γ k θ).pos v w ∧ (Passage.ray V z γ k θ).fresh w := by
  obtain ⟨T, T', hT, hTa, e, he⟩ := start_rev h h' hNV hN hz hpast
  have hal : ∀ q ≤ T', q ∈ N25_6Fin.Alive (around V z) γ := fun q hq => low_alive hTa hq
  have hpos : ∀ q ∈ N25_6Fin.Alive (around V z) γ,
      (Passage.ray V z γ k θ).pos q = N25_6Fin.posAt (around V z) γ q + z := fun q hq =>
    h.fine.pos_eq (p := .flow k 0 0) (θ := θ) (j := 0) hq
  have he' : ∀ r : Iic T, (Passage.ray V z γ k θ).pos (e r) = ln F θ z g r := fun r => by
    rw [hpos _ (hal _ (e r).2)]; exact he r
  set w : ℝ := ((e ⟨v, hT.le⟩ : Iic T') : ℝ) with hw
  have hwT : w ≤ T' := (e ⟨v, hT.le⟩).2
  refine ⟨w, germ_of_iso e he' ⟨v, hT.le⟩ hT, (h.fine.isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc w (hal w hwT),
    ⟨hal w hwT, mem_Iic.2 le_rfl⟩, fun M hM h1 => ?_⟩
  have h2 : Fr (Passage.ray V z γ k θ).pos w := Fr.iso e he' ⟨v, hT.le⟩ hf
  have h3 : ((Passage.ray V z γ k θ).I ∩ Iic w) \ M ⊆ Iic w \ M := fun q hq => ⟨hq.1.2, hq.2⟩
  exact h2 M hM (closure_mono (image_mono h3) h1)

end IGBlueprint.Lib.N40_3Per
