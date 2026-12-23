import IGBlueprint.Lib.N37_4FinGeqFit
import IGBlueprint.Lib.N37_4FinGeqUnz
import IGBlueprint.Lib.N37_4FinTipInl

/-!
# Node 37.4: the change of coordinates after the stop

`goes_small`: a chord which runs through the tail of the ray (`Goes`) is small until the time `t`. `goes_tau`: after unzipping this piece the change
of coordinates from the chart to the view is an inlay `τ` of the nest `i.N₁`, and it covers `Q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N37_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (ext Hull hull_trace)
open IGBlueprint.Lib.N27_1Fin (CapChart hat hat_up kcap closure_kcap kcap_region S0 points_win)
open IGBlueprint.Lib.N27_3Fin (edgeS edge_sub off_edge)
open IGBlueprint.Lib.N28_2P2 (Inlay)
open IGBlueprint.Lib.N28_2P3 (seat)

variable {e : PlaneRay} {T S : ℝ} {v : SlitView} {C : Window} {q ρ : ℝ} {i : Chx} {a : Stage} {t : ℝ≥0}

/-- **The chord is small.** -/
theorem goes_small (hi : i.Ok) (hg : e.geometricTo T) (hs : (i.s : ℝ) < T) (hp : ∀ w ∈ Hi, i.g w ≠ seat i.r)
    {ε₀ : ℝ} (htl : ∀ y ∈ Ioc (i.s : ℝ) T, ∃ u ∈ kcap i.h i.a₁, ‖u‖ ≤ ε₀ ∧ e.η y = i.χ ρ e u) (hG : Goes ρ e T i a t) :
    (∀ s ∈ Ioc 0 t, 0 < (a.η s).im ∧ ‖a.η s‖ ≤ ε₀ ∧ i.χ ρ e (a.η s) ∈ e.η '' Ioc (i.s : ℝ) T) ∧
      (∀ y ∈ Ioc (i.s : ℝ) T, ∃ s ∈ Ioc 0 t, e.η y = i.χ ρ e (a.η s)) ∧ i.χ ρ e (a.η t) = e.η T := by
  obtain ⟨σ, hσc, hσm, hσ0, hσT, hσ⟩ := hG.clock
  have hsm : (i.s : ℝ) ∈ Icc (i.s : ℝ) T := ⟨le_rfl, hs.le⟩
  have hTm : T ∈ Icc (i.s : ℝ) T := ⟨hs.le, le_rfl⟩
  refine ⟨fun s hs' => ?_, fun y hy => ⟨(σ y).toNNReal, ⟨?_, ?_⟩, (hσ y hy).2⟩, ?_⟩
  · obtain ⟨y, hy, hye⟩ : (s : ℝ) ∈ σ '' Icc (i.s : ℝ) T := intermediate_value_Icc hs.le hσc
      ⟨by rw [hσ0]; exact s.coe_nonneg, by rw [hσT]; exact NNReal.coe_le_coe.2 hs'.2⟩
    have hy' : y ∈ Ioc (i.s : ℝ) T := by
      refine ⟨lt_of_le_of_ne hy.1 fun h => ?_, hy.2⟩
      rw [← h, hσ0] at hye
      exact hs'.1.ne (NNReal.coe_injective hye)
    obtain ⟨h1, h2⟩ := hσ y hy'
    rw [hye, Real.toNNReal_coe] at h1 h2
    obtain ⟨u, hu, hu', hue⟩ := htl y hy'
    have h3 := chi_inj (ρ := ρ) hi hg hs.le hp h1.1 hu.1 (h2.symm.trans hue)
    exact ⟨h1.1, by rw [h3]; exact hu', y, hy', h2⟩
  · rw [Real.toNNReal_pos, ← hσ0]; exact hσm hsm ⟨hy.1.le, hy.2⟩ hy.1
  · rw [Real.toNNReal_le_iff_le_coe, ← hσT]; exact hσm.monotoneOn ⟨hy.1.le, hy.2⟩ hTm hy.2
  · have := (hσ T ⟨hs, le_rfl⟩).2
    rw [hσT, Real.toNNReal_coe] at this
    exact this.symm

/-- **The change of coordinates.** -/
theorem goes_tau {N : Nest} {Q : Set ℂ} {c b M R ε ε' ε₀ m₁ m₄ : ℝ} (hv : AtRay v C e T S) (hN : N.valid) (hNI : N.outer.flat ⊆ v.I)
    (hi : i.Ok) (hQp : IsPreconnected Q) (hQ0 : (0 : ℂ) ∈ Q) (hQH : Q ⊆ insert 0 H)
    (hF : Frame v e T i.r c (points N.middle.inside) Q i.m i.k i.h b M R) (hs : (i.s : ℝ) < T)
    (hL : Late e T i.r R ε ε' i.s) (hεM : ε ≤ M) (hεm : ε ≤ m₁ / 2)
    (hgap : ∀ z ∈ closure (kcap i.h b), ∀ w ∈ edgeS i.h i.a₁, m₁ ≤ dist (i.g z) (i.g w))
    (hunif : ∀ z ∈ closure (kcap i.h i.a₁), ∀ w, ‖w - z‖ < m₄ → ‖i.g w - i.g z‖ < m₁ / 2)
    (hroot : ∀ p ∈ H, ‖p‖ < ε' → ∃ u ∈ kcap i.h i.a₁, ‖u‖ ≤ ε₀ ∧ i.g u = p) (hε₀ : 0 < ε₀) (h₄ : 176 * ε₀ < m₄)
    (h₅ : 176 * ε₀ < 1 - i.a₄) (hR : Rgl q a) (hG : Goes ρ e T i a t) :
    ∃ (τ : ℂ → ℂ) (β : ℂ → ℝ), Inlay i.N₁ (τ '' H) (τ Complex.I) τ β ∧
      MapsTo τ H (points N.middle.inside) ∧ (∀ z ∈ H, localCoord v.f (τ z) = i.χ ρ e (a.unzip t z)) ∧
      Q ⊆ τ '' (kcap i.h i.a₁ ∪ Complex.ofReal '' Ioo (-(i.a₁ : ℝ)) i.a₁) := by
  have hg := hv.geoT
  have hp : ∀ w ∈ Hi, i.g w ≠ seat i.r := hF.pole
  have hMH : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨k1, k2, k3⟩ := goes_small hi hg hs hp (fun y hy => chi_tail (ρ := ρ) hg hs.le hL hroot hy) hG
  have hup : ∀ s ∈ Ioc 0 t, 0 < (a.η s).im := fun s hs => (k1 s hs).1
  have hη : ∀ s ∈ Ioc 0 t, ‖a.η s‖ ≤ ε₀ := fun s hs => (k1 s hs).2.1
  have hun := fun {z : ℂ} (hz : z ∈ H) => unzip_near hR hG.pos hG.live hε₀ hup hη hz
  have hdu := hR.1.reg.unzip hG.live.le
  have ha₄ : (0 : ℝ) < i.a₄ := hi.h₁.trans (hi.h₂.trans (hi.h₃.trans hi.h₄))
  set f := localCoord v.f with hf
  set φ := fun z => i.χ ρ e (a.unzip t z) with hφ
  have hsplit : ∀ z ∈ H, φ z ∈ f '' points N.middle.inside ∧ ‖co i.r e T (φ z) - i.g (a.unzip t z)‖ < ε := fun z hz => by
    rcases chi_split (ρ := ρ) hi hg hs.le hp hv hF hMH hL hεM (hun hz).2.1 with ⟨y, hy, h1⟩ | h1
    · obtain ⟨s, hs', h2⟩ := k2 y hy
      exact absurd (chi_inj (ρ := ρ) hi hg hs.le hp (hun hz).2.1 (hup s hs') (h1.symm.trans h2)) ((hun hz).2.2 s hs')
    · exact h1
  have hsub : e.trace i.s ⊆ e.trace T := insert_subset_insert (image_mono (Iic_subset_Iic.2 hs.le))
  have hHi : ∀ z ∈ H, z ∈ Hi := fun z hz => Or.inl hz
  have hcont := chi_cont (ρ := ρ) hi hg hs.le hp
  -- the boundary values of the chart after unzipping
  have hlim : ∀ (x : ℝ) (p : ℂ), p ∈ Hi → Tendsto (a.unzip t) (𝓝[H] (x : ℂ)) (𝓝 p) → Tendsto φ (𝓝[H] (x : ℂ)) (𝓝 (i.χ ρ e p)) :=
    fun x p hp' h1 => (hcont p hp').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, eventually_nhdsWithin_of_forall fun z hz => hHi _ (hun hz).2.1⟩)
  have htH : a.η t ∈ Hi := hHi _ (hup t ⟨hG.pos, le_rfl⟩)
  obtain ⟨k, hk, hkm, hkf⟩ := tau_chart (f := f) (φ := φ) (Ω := points N.middle.inside) (K := e.trace T) (p₀ := e.η T) ha₄ hv.diff_on hv.inj_on hMH
    ((N4_1.isCompact_closure_cap hN.2.1).isBounded.subset subset_closure) ((chi_diff (ρ := ρ) hi hg hs.le hp).comp hdu.2.1 hdu.2.2.1)
    ((chi_inj (ρ := ρ) hi hg hs.le hp).comp hdu.2.2.2 hdu.2.2.1) (fun z hz => (hsplit z hz).1)
    (fun z hz h => Hull.ext_disjoint (hv.off hz) h) (fun x hx => by
      obtain ⟨p, h1, h2, h3⟩ := unzip_bdry hR hG.pos hG.live hε₀ hup hη x
      rcases h3 with h3 | ⟨s, hs', rfl⟩
      · have h4 : p ∈ Hi := by
          refine Or.inr ⟨h3, ?_⟩
          have h5 := (Complex.abs_re_le_norm (p - x)).trans h2
          rw [Complex.sub_re, Complex.ofReal_re] at h5
          have h6 := abs_sub_abs_le_abs_sub p.re x
          linarith
        exact ⟨_, hsub (chi_real hi hg hs.le h4 h3), hlim x p h4 h1⟩
      · obtain ⟨y, hy, h4⟩ := (k1 s hs').2.2
        exact ⟨_, by rw [← h4]; exact mem_insert_of_mem _ ⟨y, hy.2, rfl⟩, hlim x _ (hHi _ (hup s hs')) h1⟩)
    (by
      have h1 := unzip_tip hR hG.live
      have h2 := hlim 0 _ htH (by rw [Complex.ofReal_zero]; exact h1)
      rwa [k3, Complex.ofReal_zero] at h2)
    (fun x hx hx0 => by
      have hxm : x ∈ N.middle.flat := N4_1.cap_real_mem_flat_of_closure hN.2.1 hx
      have hxI : x ∈ v.I := hNI ⟨hN.2.2.2.2.1.le.trans hxm.1, hxm.2.trans hN.2.2.2.2.2.1.le⟩
      have h1 : v.f (realPt x) ≠ pt (e.η T) := fun h => hx0 (hv.inj x hxI (h.trans hv.tip.symm))
      obtain ⟨U, O, hU, hO, h2, h3, h4⟩ := t2_separation h1
      refine ⟨pt ⁻¹' O, (hO.preimage OnePoint.continuous_coe).mem_nhds h3, ?_⟩
      have h5 := (hv.valid.2.2.2.2.2.1 (realPt x) (Or.inr ⟨x, hxI, rfl⟩)).tendsto
      have h6 : Tendsto pt (𝓝[H] (x : ℂ)) (𝓝[half ∪ realPt '' v.I] (realPt x)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨OnePoint.continuous_coe.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with z hz using Or.inl ⟨z, hz, rfl⟩
      filter_upwards [(h5.comp h6).eventually (hU.mem_nhds h2), self_mem_nhdsWithin] with z h7 hz h8
      have h9 : v.f (pt z) ∈ U := h7
      rw [hv.pt_eq hz] at h9
      exact Set.disjoint_left.1 h4 h9 h8)
  set τ₀ := N28_2FinPer.back f ∘ φ with hτ₀
  have hh := hi.hh
  have ha₁ := hi.h₁
  have ha14 : (i.a₁ : ℝ) < i.a₄ := hi.h₂.trans (hi.h₃.trans hi.h₄)
  have hEq : EqOn (hat τ₀ k) τ₀ H := fun z hz => hat_up hz
  have hout : points i.N₁.outer.inside = kcap i.h i.a₃ := points_win (N27_1Fin.isOpen_kcap _ _)
  obtain ⟨β, hβ⟩ := cap_inlay hk hi.valid₁ (by
    rw [hout]
    have h3 := hi.h₁.trans (hi.h₂.trans hi.h₃)
    exact fun z hz => hk.dom' (kcap_region hh h3) (by linarith [hi.h₄]) hi.h₄ hz)
  have hcov := set_sub hk hh ha₁ ha14 hQp hQ0 (fun w hw => by
    rcases hQH hw with h1 | h1
    · rw [h1]; simp
    · exact le_of_lt (show (0 : ℝ) < w.im from h1)) (fun w hw hwQ => by
    have hwc := edge_sub hh ha₁ hw
    rcases hw.1.eq_or_lt with h1 | h1
    · -- a real point of the edge
      have h2 : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h1.symm)
      have hwS : w ∈ S0 i.a₄ := hk.dom' (kcap_region hh ha₁) (by linarith) ha14 hwc
      have h3 : hat τ₀ k w = 0 := by
        rcases hQH hwQ with h4 | h4
        · exact h4
        · exact absurd ((hk.im_pos hwS).1 h4) (by rw [← h1]; exact lt_irrefl _)
      have h4 := hk.injS0 hwS (N27_1Fin.zero_mem_S0 ha₄) (h3.trans hk.hat_zero.symm)
      have h5 := hw.2
      rw [h4] at h5
      have : (i.a₁ : ℝ) ^ 2 = 0 := by simpa using h5.symm
      exact ha₁.ne' (pow_eq_zero_iff two_ne_zero |>.1 this)
    · rw [hEq h1] at hwQ
      obtain ⟨z, hz, h2⟩ := hF.cover _ hwQ (hMH (hkm h1))
      have h3 : f (τ₀ w) = φ w := hkf w h1
      rw [← hf, h3] at h2
      have h4 := (hsplit w h1).2
      have h5 := hunif w hwc _ ((hun h1).1.trans_lt h₄)
      have h6 := hgap z hz w hw
      have h7 : i.g z = co i.r e T (φ w) := h2
      rw [h7, dist_eq_norm] at h6
      have h8 := norm_sub_le_norm_sub_add_norm_sub (co i.r e T (φ w)) (i.g (a.unzip t w)) (i.g w)
      linarith)
  refine ⟨hat τ₀ k, β, ?_, fun z hz => by rw [hEq hz]; exact hkm hz, fun z hz => by rw [hEq hz]; exact hkf z hz, fun w hw => ?_⟩
  · rw [hEq.image_eq, hEq (show Complex.I ∈ H by show (0 : ℝ) < Complex.I.im; simp)]; exact hβ
  · obtain ⟨z, hz, h1⟩ := hcov hw
    refine ⟨z, ?_, h1⟩
    rcases off_edge hh ha₁ hz.1 hz.2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨z.re, abs_lt.1 h2.2, Complex.ext rfl (by simpa using h2.1.symm)⟩

end IGBlueprint.Lib.N37_4Fin
