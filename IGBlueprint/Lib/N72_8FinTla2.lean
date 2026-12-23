import IGBlueprint.Lib.N72_8FinTla2New
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 72.8: `LapStep`

`lapStep`: the stage on the right of the lap stands also on the right of the path of a partner, seen in a tube.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS CapSlit Matched turnSet)

variable {k d : ℝ} {ℋ : Set ℝ} {w₁ v : Word} {τ : Tsn.Tube}

/-- The opening weight on the left is read off the matching heights. -/
theorem open_left (hk : 0 < k) (hv : v.ordered) (hτ : τ.Good) (hM : Matched k τ v w₁) (h0 : Ok k ℋ w₁ 0) : v.cum .left 0 = 0 := by
  have hl := lam_pos hk
  obtain ⟨δ, hδ, η, -, h1, h2⟩ := h0
  have hη : η = -lam k := h1 ⟨by linarith, by linarith⟩
  obtain ⟨s, hs, h3⟩ := hM 0 (inn_closure (inn_zero hτ))
  have hc : Continuous fun t : ℝ => (τ.ψ t).re := Complex.continuous_re.comp ((tube_cont hτ).1.comp_continuous Complex.continuous_ofReal fun t => by simp)
  have hc0 : (τ.ψ (0 : ℝ)).re = 0 := by rw [Complex.ofReal_zero, hτ.zero]; simp
  have e1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), v.cum .left (-t) = v.cum .left 0 := by
    have h4 : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
    exact h4.eventually (N5_2Fin.eventually_cum v .left 0)
  have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (0 - s) (0 + s) ∧ t ∈ τ.J ∧ (τ.ψ t).re ∈ Ioo (0 - δ) (0 + δ) :=
    Filter.Eventually.and (Ioo_mem_nhds (by linarith) (by linarith)) (Filter.Eventually.and (hτ.opn.mem_nhds hτ.mem)
      (hc.continuousAt.eventually (by show Ioo (0 - δ) (0 + δ) ∈ 𝓝 ((τ.ψ (0 : ℝ)).re); rw [hc0]; exact Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨t, ⟨h4, h5, h6, h7⟩, h8⟩ := ((e1.and (nhdsWithin_le_nhds e2)).and self_mem_nhdsWithin).exists
  have ht : t < 0 := h8
  obtain ⟨h9, -, h10⟩ := h3 t h5 ht.ne
  rw [(h2 _ h7).2.2 ((psi_sign hτ h6).2.1 ht), hη, N62_8Fin.height_at hv k (s := .left) (show 0 < Side.left.sign * t by simp only [Side.sign]; linarith) h9,
    abs_of_neg ht, h4] at h10
  simp only [Side.sign] at h10
  have h11 : lam k * v.cum .left 0 = 0 := by linarith [h10, mul_add (lam k) 1 (v.cum .left 0)]
  exact (mul_eq_zero.1 h11).resolve_left hl.ne'

/-- The set of all points of the plane whose real points are good. -/
def Nbd (k : ℝ) (ℋ : Set ℝ) (w : Word) : Set ℂ := {z | z.im ≠ 0} ∪ Complex.re ⁻¹' {y | Ok k ℋ w y}

theorem nbd_open {w : Word} : IsOpen (Nbd k ℋ w) := (isOpen_ne.preimage Complex.continuous_im).union (ok_open.preimage Complex.continuous_re)

theorem nbd_real {w : Word} {z : ℂ} (hz : z ∈ Nbd k ℋ w) (h : z.im = 0) : Ok k ℋ w z.re := hz.resolve_left fun h' => h' h

/-- **The partner of the lap.** -/
theorem lapStep : LapStep := by
  intro hTL hTP hLG hTE k hk E₁ hE₁ ℋ 𝒟 hℋ h𝒟
  have hk0 : 0 < k := hk.1
  obtain ⟨En, hEn, hn⟩ := exists_nice hk
  obtain ⟨Eg, hEg, hg⟩ := hLG k hk
  obtain ⟨𝒯, h𝒯, hgood, htube⟩ := hTE
  have hfull : FullS k (E₁ ∩ (En ∩ Eg)) := ⟨hE₁.1.inter (hEn.1.inter hEg.1), fun w hw => by
    filter_upwards [hE₁.2 w hw, hEn.2 w hw, hEg.2 w hw] with z h1 h2 h3 using ⟨h1, h2, h3⟩⟩
  set 𝒲 : Set Word := {v | ∃ c : List (ℚ × lst k ℋ), Neg c ∧ wrd k c = v} with h𝒲
  have h𝒲c : 𝒲.Countable := (wrd_countable (k := k) (lst_countable (k := k) hℋ)).mono (by rintro v ⟨c, -, hc⟩; exact ⟨c, hc⟩)
  set 𝒟' : Set ℝ := {d ∈ 𝒟 | 0 < d ∧ d < 2 * lam k} with h𝒟'
  set A : Word → Set HField := fun v => {f | ∀ d ∈ 𝒟', f ∈ turnSet (E₁ ∩ (En ∩ Eg)) k d v} with hA
  obtain ⟨E₂, hE₂, hpart⟩ := hTP k hk 𝒯 h𝒯 hgood 𝒲 h𝒲c (fun v ⟨c, hc, he⟩ => by rw [← he]; exact N5_2.ready_of_legal (wrd_legal hk0 (lst_lt hk0) hc).1) A
    (fun v ⟨c, hc, he⟩ => (ae_ball_iff (h𝒟.mono fun _ hd => hd.1)).2 fun d hd => by
      rw [← he]; exact hTL k hk _ hfull d hd.2.1 hd.2.2 _ (wrd_legal hk0 (lst_lt hk0) hc).1 (wrd_low hk0 (lst_lt hk0) hc hd.2.1 hd.2.2))
  refine ⟨E₂ ∩ (En ∩ Eg), ⟨hE₂.1.inter (hEn.1.inter hEg.1), fun w hw => by
    filter_upwards [hE₂.2 w hw, hEn.2 w hw, hEg.2 w hw] with z h1 h2 h3 using ⟨h1, h2, h3⟩⟩, fun w₁ X₁ h hX w Y g d hd hd0 hd1 Γ a r q T₁ t t₁ y₀ ν hC => ?_⟩
  have nX := hn _ _ _ hX.2.1
  obtain ⟨-, -, -, ρ, hρ, hstay⟩ := hC.stay
  have hr := hC.rad
  set R := (ρ + r) / 2 with hRd
  have hR : R ∈ Ioo 0 r := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hρR : ρ < R := by linarith [hρ.2]
  have hcapR : hdk R ⊆ cap r := hdk_cap hR.2
  -- the points of `X₁` on the base ahead
  have hahead : ∀ u ∈ Ioo 0 T₁, ∃ x ∈ Ioo (-r) 0, ν x = u ∧ tr X₁ u = Γ x := fun u hu => by
    rw [← hC.onto] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact ⟨x, hx, rfl, tr_pt (hC.ahead x hx)⟩
  have hup : ∀ z ∈ hdk R, 0 ≤ (Γ z).im := fun z hz => by
    rcases hz.1.eq_or_lt with h0 | h0
    · set x := z.re with hx
      have hzx : z = (x : ℂ) := Complex.ext (by simp [hx]) (by simp [← h0])
      have hxr : x ∈ Ioo (-r) r := by
        have := (hcapR hz).2
        rw [hzx, Complex.norm_real, Real.norm_eq_abs, abs_lt] at this; exact this
      rw [hzx]
      rcases lt_trichotomy x 0 with h1 | h1 | h1
      · have hx' : x ∈ Ioo (-r) 0 := ⟨hxr.1, h1⟩
        have ho : ν x ∈ Ioo 0 T₁ := by rw [← hC.onto]; exact ⟨x, hx', rfl⟩
        rw [← tr_pt (hC.ahead x hx')]
        exact (nX.pt_tr ⟨ho.1.le, ho.2.trans hC.time.2⟩).2
      · rw [h1, Complex.ofReal_zero, hC.zero]; simp
      · exact (hC.behind x ⟨h1, hxr.2⟩).1.ge
    · exact le_of_lt (show 0 < (Γ z).im from hC.maps ⟨h0, by simpa using (hcapR hz).2⟩)
  -- the tube
  set S : Set ℂ := Γ '' hdk R with hSd
  have hcR : ContinuousOn Γ (hdk R) := hC.cont.mono hcapR
  have h0R : (0 : ℂ) ∈ hdk R := ⟨by simp, by simpa using hR.1.le⟩
  obtain ⟨τ, hτ𝒯, hψN, M, -, hSM, hMV, hMr⟩ := htube S (Nbd k ℋ w₁) ((hdk_compact R).image_of_continuousOn hcR)
    ⟨⟨_, 0, h0R, rfl⟩, (hdk_convex R).isPreconnected.image _ hcR⟩ ⟨0, h0R, hC.zero⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hup z hz)
    (disk_compl hR.1 hcR (hC.inj.mono hcapR)) nbd_open (by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h0 : (Γ z).im = 0
      · exact Or.inr (ok_real hk0 nX hC (hcapR hz) (Complex.ext (by simp) (by simp [h0])))
      · exact Or.inl h0)
  have hτ := hgood τ hτ𝒯
  have hSits : Sits τ Γ R := by
    have h1 : ∀ z ∈ hdk R, Γ z ∈ H → Γ z ∈ τ.ψ '' points τ.V := fun z hz hH => hMV ⟨hSM ⟨z, hz, rfl⟩, hH⟩
    refine ⟨fun z hz => ?_, h1⟩
    rcases (hup z hz).eq_or_lt with h0 | h0
    · have h2 : Γ z = ((Γ z).re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      obtain ⟨y, hy, h3, h4⟩ := hMr (Γ z).re (by rw [← h2]; exact hSM ⟨z, hz, rfl⟩)
      exact ⟨y, Or.inr ⟨y, ⟨hy, h4⟩, rfl⟩, by rw [h3, ← h2]⟩
    · exact image_mono subset_union_left (h1 z hz h0)
  -- the word and the partner
  obtain ⟨c, hc, hM⟩ := exists_matched (ℋ := ℋ) (w₁ := w₁) hk0 hτ fun x hx => nbd_real (hψN x (by simp)) (hτ.real x hx).1
  obtain ⟨hleg, hcumr, hcl⟩ := wrd_legal (k := k) hk0 (lst_lt hk0) hc
  have hop : openingWord (wrd k c) = Word.adjacent 0 0 := by
    have h1 := open_left hk0 hleg.1 hτ hM (ok_real (ℋ := ℋ) hk0 nX hC (hcapR h0R) (y := 0) (by rw [hC.zero]; simp))
    unfold openingWord; rw [h1, hcumr 0 le_rfl]
  obtain ⟨h', hh', hf⟩ := hpart w₁ X₁ h hX.1 τ hτ𝒯 (wrd k c) ⟨c, hc, rfl⟩ hM
  obtain ⟨XL, XR, hT⟩ := mem_turnSet.1 (hh' d ⟨hd, hd0, hd1⟩)
  have nL := hn _ _ _ hT.1.2.1
  have hL1 : XL.path.run 1 = pole := hT.2.2.2.1.2.1
  have hRm : -R ∈ Ioo (-r) 0 := ⟨by linarith [hR.2], by linarith [hR.1]⟩
  have hTI : ν (-R) ∈ Ioo 0 T₁ := by rw [← hC.onto]; exact ⟨-R, hRm, rfl⟩
  obtain ⟨σ, hσ, hF⟩ := lap_follow hg hτ (match_tube hτ hM hf) (hop.trans hC.opening.symm) nX nL hX.2.2 hT.1.2.2 hL1 ⟨hTI.1, hTI.2.trans hC.time.2⟩ fun u hu => by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0, tr_pt nX.start, ← hC.zero]; exact hSits.1 0 h0R
    · obtain ⟨x, hx, hxu, he⟩ := hahead u ⟨h0, hu.2.trans_lt hTI.2⟩
      rw [he]
      refine hSits.1 x ⟨by simp, ?_⟩
      have h1 : -R ≤ x := by
        by_contra hcon
        have h2 := hC.anti ⟨hx.1, hx.2.le⟩ ⟨hRm.1, hRm.2.le⟩ (not_le.1 hcon)
        rw [hxu] at h2; exact absurd hu.2 (not_le.2 h2)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨h1, by linarith [hx.2, hR.1]⟩
  have hTurned : Turned E₁ k d (wrd k c) h' XL XR := by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hT
    refine ⟨a1.1, a2.1, a3, a4, a5, a6, fun P hP hs => ?_⟩
    obtain ⟨P', b1, b2, b3, b4, v, XP, b5, b6, b7, b8⟩ := a7 P hP hs
    exact ⟨P', b1, b2, b3, b4, v, XP, b5, b6, b7, b8.1⟩
  refine ⟨τ, hτ, wrd k c, XL, XR, h', hleg, wrd_low hk0 (lst_lt hk0) hc hd0 hd1, hcl, hTurned, hf, chr τ Γ, fun z => a z - τ.β (chr τ Γ z), R, σ (ν (-R)), σ ∘ ν, hR.2.le,
    new_slit hC hτ hR hSits hf hM hop hcl nL ⟨ρ, ⟨hρ.1, hρR⟩, hstay⟩ hσ hF, fun z hz hzR => ?_⟩
  obtain ⟨h1, h2⟩ := chr_eq hSits (cap_hdk ⟨hz, hzR⟩)
  exact ⟨dom_up hτ h2, h1, fun y hy => dom_ofReal hτ (by rw [← hy]; exact h2)⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
