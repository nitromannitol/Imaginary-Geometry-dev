import IGBlueprint.Lib.N79_1FedDrlSub

/-!
# `DoorList` of node 79.1: the proof

Let `d` be a door and `x` a real point of its half disc. Take a door `g` of the countable dense family which is uniformly near `d`, and restrict it to a rational half disc
about `x`. By the enclosing lemma, used twice, the image of the small half disc under `g` is in the image of `d`, and it contains the image under `d` of a smaller half disc
about `x`. No property of the wall is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N79_1FedDrl

open IGBlueprint IGBlueprint.Lib.N79_1FedPsd
open IGBlueprint.AnnularCut (halfDisc)

variable {d : Door} {K : Set ℂ} {o ρ : ℝ}

theorem On.wall' (h : d.On K o ρ) {ζ : ℂ} (hζ : ζ ∈ d.low) (h0 : ζ.im = 0) : d.Θ ζ ∈ K := by
  have e : ((ζ.re : ℝ) : ℂ) = ζ := Complex.ext rfl (by simp [h0])
  rw [← e]
  refine h.wall ζ.re ?_
  have h2 := hζ.2
  rwa [← e, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h2

theorem On.open_image (h : d.On K o ρ) {x r : ℝ} (hs : ho x r ⊆ d.low) : IsOpen (d.Θ '' ho x r) := by
  refine QuantumZipper.CA.isOpen_image_of_injOn' ho_open (h.diff.mono ?_) (h.inj.mono hs)
  rw [points_half]
  exact fun ζ hζ => ⟨hζ.1, (hs hζ).2⟩

/-- **Countably many doors are enough for one wall.** -/
theorem doorList : DoorList := by
  intro K o ρ _ _
  obtain ⟨D, hD⟩ := exists_dense_list K o ρ
  refine ⟨D, fun d hd x hx => ?_⟩
  have hε : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  set r : ℝ := d.ε / 28 with hr
  have hr0 : 0 < r := by positivity
  have hεr : (d.ε : ℝ) = 28 * r := by rw [hr]; ring
  have hxn : ‖(x : ℂ) + ((d.c : ℝ) : ℂ)‖ < 28 * r := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, ← hεr]; exact hx
  -- the half discs about `x`
  have hcmp : hn x (14 * r) ⊆ cmp d.c d.ε := fun ζ hζ => by
    refine ⟨hζ.1, ?_⟩
    have h1 := norm_add_le (ζ - x) ((x : ℂ) + ((d.c : ℝ) : ℂ))
    rw [show ζ - x + ((x : ℂ) + ((d.c : ℝ) : ℂ)) = ζ + ((d.c : ℝ) : ℂ) by ring] at h1
    rw [hεr]; linarith [hζ.2]
  have hclow : ∀ g : Door, g.c = d.c → g.ε = d.ε → cmp d.c d.ε ⊆ g.low := fun g e1 e2 ζ hζ => by
    refine ⟨hζ.1, ?_⟩
    have h2 := hζ.2
    rw [e1, e2]; linarith
  have hdl : hn x (14 * r) ⊆ d.low := hcmp.trans (hclow d rfl rfl)
  have hdc := hd.cont.mono hdl
  have hdi := hd.inj.mono hdl
  -- the constants
  obtain ⟨η₁, h1, H1⟩ := gap (a := 12 * r) (b := 14 * r) (by linarith) (by linarith) le_rfl hdc hdi
  obtain ⟨η₂, h2, H2⟩ := gap (a := 2 * r) (b := 4 * r) (R := 14 * r) (by linarith) (by linarith) (by linarith) hdc hdi
  set p : ℂ := (x : ℂ) + r * Complex.I with hp
  have hp2 : ∀ s, r < s → p ∈ ho x s := fun s hs => mid_mem hr0 hs
  have hop : IsOpen (d.Θ '' ho x (2 * r)) := On.open_image hd ((ho_sub.trans (hn_mono (by linarith))).trans hdl)
  obtain ⟨η₃, h3, H3⟩ := Metric.isOpen_iff.1 hop (d.Θ p) ⟨p, hp2 _ (by linarith), rfl⟩
  obtain ⟨g, hg, e1, e2, hclose, hn'⟩ := hD d hd (min η₁ (min η₂ η₃)) (lt_min h1 (lt_min h2 h3))
  have hgl : hn x (14 * r) ⊆ g.low := hcmp.trans (hclow g e1 e2)
  have hgp : g.Θ p ∈ d.Θ '' ho x (2 * r) := H3 (by
    rw [mem_ball, dist_eq_norm]
    exact (hclose p (hcmp (ho_sub (hp2 _ (by linarith))))).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsm : ∀ {s : ℝ}, s ≤ 14 * r → hn x s ⊆ hn x (14 * r) := fun h => hn_mono h
  -- the image under `g` is in the image under `d`
  have A : g.Θ '' hn x (12 * r) ⊆ d.Θ '' hn x (14 * r) := by
    refine enclose (K := K) (ζ₀ := p) (by linarith) hdc (On.open_image hd (ho_sub.trans hdl)) (fun ζ hζ h0 => On.wall' hd (hdl hζ) h0)
      (hg.cont.mono ((hsm (by linarith)).trans hgl)) (fun ζ hζ h0 => (hg.room ζ (hgl (hsm (by linarith) hζ)) h0).1) (fun ζ hζ w hw e he => ?_)
      (hp2 _ (by linarith)) (image_mono (show ho x (2 * r) ⊆ ho x (14 * r) from fun z hz => ⟨hz.1, hz.2.trans (by linarith)⟩) hgp)
    have h4 := H1 ζ hζ w hw e
    rw [he] at h4
    exact absurd ((hclose ζ (hcmp (hsm (by linarith) hζ))).trans_le (min_le_left _ _)) (not_lt.2 h4)
  -- the image under `g` contains the image under `d` of a smaller half disc
  have B : d.Θ '' hn x (2 * r) ⊆ g.Θ '' hn x (4 * r) := by
    obtain ⟨w₀, hw₀, e₀⟩ := hgp
    refine enclose (K := K) (ζ₀ := w₀) (by linarith) (hg.cont.mono ((hsm (by linarith)).trans hgl))
      (On.open_image hg ((ho_sub.trans (hsm (by linarith))).trans hgl)) (fun ζ hζ h0 => On.wall' hg (hgl (hsm (by linarith) hζ)) h0)
      (hdc.mono (hsm (by linarith))) (fun ζ hζ h0 => (hd.room ζ (hdl (hsm (by linarith) hζ)) h0).1) (fun ζ hζ w hw e he => ?_)
      hw₀ (e₀ ▸ mem_image_of_mem _ (hp2 _ (by linarith)))
    have h4 := H2 ζ hζ w hw e
    rw [← he, norm_sub_rev] at h4
    exact absurd ((hclose w (hcmp (hsm (by linarith) hw))).trans_le ((min_le_right _ _).trans (min_le_left _ _))) (not_lt.2 h4)
  -- the rational half disc
  obtain ⟨c', hc1, hc2⟩ := exists_rat_btwn (show -x < -x + r / 2 by linarith)
  obtain ⟨ε', he1, he2⟩ := exists_rat_btwn (show 9 / 2 * r < 5 * r by linarith)
  have hcx : ‖(x : ℂ) + ((c' : ℝ) : ℂ)‖ < r / 2 := by
    rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  set g' : Door := cut c' ε' g with hg'
  have hlow : g'.low ⊆ hn x (12 * r) := fun ζ hζ => by
    refine ⟨hζ.1, ?_⟩
    have h5 : ‖ζ + ((c' : ℝ) : ℂ)‖ < 2 * (ε' : ℝ) := hζ.2
    have h6 := norm_sub_le (ζ + ((c' : ℝ) : ℂ)) ((x : ℂ) + ((c' : ℝ) : ℂ))
    rw [add_sub_add_right_eq_sub] at h6
    linarith
  have hcore : hn x (4 * r) ⊆ g'.core := fun ζ hζ => by
    refine ⟨hζ.1, ?_⟩
    show ‖ζ + ((c' : ℝ) : ℂ)‖ < (ε' : ℝ)
    have h6 := norm_add_le (ζ - x) ((x : ℂ) + ((c' : ℝ) : ℂ))
    rw [show ζ - x + ((x : ℂ) + ((c' : ℝ) : ℂ)) = ζ + ((c' : ℝ) : ℂ) by ring] at h6
    linarith [hζ.2]
  have hε' : 0 < ε' := by
    have : (0:ℝ) < ε' := by linarith
    exact_mod_cast this
  obtain ⟨n, hn0⟩ := hn' c' ε'
  have hxl : (x : ℂ) ∈ hn x (2 * r) := ⟨by simp, by simp [hr0.le]⟩
  refine ⟨n, ?_, ?_, ?_⟩ <;> rw [hn0]
  · exact On.sub hg hε' (hlow.trans ((hsm (by linarith)).trans hgl))
  · exact (image_mono hlow).trans (A.trans (image_mono hdl))
  · obtain ⟨w, hw, ew⟩ := B ⟨x, hxl, rfl⟩
    have hw0 : w.im = 0 := by
      by_contra hne
      refine (hg.room w (hgl (hsm (by linarith) hw)) (lt_of_le_of_ne hw.1 (Ne.symm hne))).1 ?_
      rw [ew]
      exact On.wall' hd (hdl (hsm (by linarith) hxl)) (by simp)
    have ewr : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl (by simp [hw0])
    refine ⟨w.re, ?_, by show g.Θ (w.re : ℂ) = _; rw [ewr, ew], ?_⟩
    · have h7 := (hcore hw).2
      rwa [← ewr, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs] at h7
    -- the neighbourhood
    set Z : Set ℂ := hn (-d.c) d.ε ∩ {ζ | 2 * r ≤ ‖ζ - (x : ℂ)‖} with hZ
    have hZl : Z ⊆ d.low := fun ζ hζ => by
      refine ⟨hζ.1.1, ?_⟩
      have h8 := hζ.1.2
      rw [Complex.ofReal_neg, sub_neg_eq_add] at h8
      linarith
    have hZc : IsCompact (d.Θ '' Z) :=
      (hn_compact.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)).image_of_continuousOn (hd.cont.mono hZl)
    refine mem_nhdsWithin.2 ⟨(d.Θ '' Z)ᶜ, hZc.isClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨z, hz, ez⟩
      have h9 : z = x := hd.inj (hZl hz) (hdl (hsm (by linarith) hxl)) ez
      have h10 : 2 * r ≤ ‖z - (x : ℂ)‖ := hz.2
      rw [h9, sub_self, norm_zero] at h10
      linarith
    · rintro _ ⟨hy, ζ, hζ, rfl⟩
      have h11 : ζ ∈ hn x (2 * r) := by
        refine ⟨hζ.1, le_of_not_ge fun h => hy ⟨ζ, ⟨⟨hζ.1, ?_⟩, h⟩, rfl⟩⟩
        rw [Complex.ofReal_neg, sub_neg_eq_add]; exact hζ.2.le
      exact image_mono hcore (B ⟨ζ, h11, rfl⟩)

end IGBlueprint.Lib.N79_1FedDrl
