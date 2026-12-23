import IGBlueprint.Lib.RingGrowthAll

/-!
A conformal bijection of the ring `r < |z| < 1` onto itself that keeps the outer edge is a rotation.
-/

noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.GrownRigid
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

/-- Every ring is connected. -/
theorem isPreconnected_ring {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsPreconnected (Ann a b) := by
  have : Ann a b = Complex.exp '' (Complex.re ⁻¹' Ioo (Real.log a) (Real.log b)) := by
    ext z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := fun h => by
        have := hz.1; rw [h, norm_zero] at this; linarith
      have hzp : 0 < ‖z‖ := norm_pos_iff.2 hz0
      refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
      show (Complex.log z).re ∈ Ioo (Real.log a) (Real.log b)
      rw [Complex.log_re]
      exact ⟨Real.log_lt_log ha hz.1, Real.log_lt_log hzp hz.2⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.norm_exp, ← Real.exp_log ha]; exact Real.exp_lt_exp.2 hw.1
      · rw [Complex.norm_exp, ← Real.exp_log hb]; exact Real.exp_lt_exp.2 hw.2
  rw [this]
  exact (((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected).image _ Complex.continuous_exp.continuousOn

theorem eq_rotation {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (Ann r 1))
    (hb : BijOn h (Ann r 1) (Ann r 1)) (zs : ℕ → ℂ) (hzs : ∀ n, zs n ∈ Ann r 1)
    (hz1 : Tendsto (fun n => ‖zs n‖) atTop (𝓝 1)) (hh1 : Tendsto (fun n => ‖h (zs n)‖) atTop (𝓝 1)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ EqOn h (fun z => c * z) (Ann r 1) := by
  have hopen : ∀ a b : ℝ, IsOpen (Ann a b) := Lib.RingGrowth.isOpen_ann
  set k := invFunOn h (Ann r 1) with hk
  have hkd : DifferentiableOn ℂ k (Ann r 1) := Lib.RingGrowth.differentiableOn_inv (hopen r 1) hd hb
  have hkm : MapsTo k (Ann r 1) (Ann r 1) := fun w hw => invFunOn_mem (hb.surjOn hw)
  have hkr : ∀ w ∈ Ann r 1, h (k w) = w := fun w hw => invFunOn_eq (hb.surjOn hw)
  have hkl : ∀ z ∈ Ann r 1, k (h z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  set C : ℝ → ℝ → Set ℂ := fun a b => {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} with hC
  have hCc : ∀ a b, IsCompact (C a b) := by
    intro a b
    refine (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset ?_ fun z hz => mem_closedBall_zero_iff.2 hz.2
    exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hCA : ∀ a b, r < a → b < 1 → C a b ⊆ Ann r 1 := fun a b ha hb1 z hz =>
    ⟨ha.trans_le hz.1, hz.2.trans_lt hb1⟩
  -- a compact set of the ring lies in a closed sub-ring
  have hsub : ∀ K : Set ℂ, IsCompact K → K ⊆ Ann r 1 → ∃ a b, r < a ∧ b < 1 ∧ a ≤ b ∧ K ⊆ C a b := by
    intro K hK hKA
    set m : ℂ := (((r + 1) / 2 : ℝ) : ℂ) with hm
    have hmn : ‖m‖ = (r + 1) / 2 := by rw [hm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hK' : IsCompact (insert m K) := hK.insert m
    have hmA : m ∈ Ann r 1 := ⟨by rw [hmn]; linarith, by rw [hmn]; linarith⟩
    have hK'A : insert m K ⊆ Ann r 1 := insert_subset hmA hKA
    obtain ⟨x, hx, hxm⟩ := hK'.exists_isMinOn (insert_nonempty _ _) continuous_norm.continuousOn
    obtain ⟨y, hy, hym⟩ := hK'.exists_isMaxOn (insert_nonempty _ _) continuous_norm.continuousOn
    exact ⟨‖x‖, ‖y‖, (hK'A hx).1, (hK'A hy).2, hxm hy,
      fun z hz => ⟨hxm (mem_insert_of_mem _ hz), hym (mem_insert_of_mem _ hz)⟩⟩
  -- a thin collar goes near one of the two edges
  have hcollar : ∀ ε, 0 < ε → r + ε < 1 - ε → ∃ a b, r < a ∧ b < 1 ∧ a ≤ b ∧
      (∀ z ∈ Ann r 1, ‖z‖ ∉ Icc a b → ‖h z‖ < r + ε ∨ 1 - ε < ‖h z‖) ∧
      (∀ U : Set ℂ, IsPreconnected U → U ⊆ Ann r 1 → (∀ z ∈ U, ‖z‖ ∉ Icc a b) →
        (∀ z ∈ U, ‖h z‖ < r + ε) ∨ (∀ z ∈ U, 1 - ε < ‖h z‖)) := by
    intro ε hε h2
    have hKA : C (r + ε) (1 - ε) ⊆ Ann r 1 := hCA _ _ (by linarith) (by linarith)
    obtain ⟨a, b, ha, hb1, hab, hK⟩ := hsub _ ((hCc _ _).image_of_continuousOn (hkd.continuousOn.mono hKA))
      (image_subset_iff.2 fun w hw => hkm (hKA hw))
    have h1 : ∀ z ∈ Ann r 1, ‖z‖ ∉ Icc a b → ‖h z‖ < r + ε ∨ 1 - ε < ‖h z‖ := by
      intro z hz hn
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      have := hK (mem_image_of_mem k (show h z ∈ C (r + ε) (1 - ε) from hcon))
      rw [hkl z hz] at this
      exact hn this
    refine ⟨a, b, ha, hb1, hab, h1, fun U hU hUA hUn => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    push Not at hc1 hc2
    obtain ⟨x, hx, hx'⟩ := hc1
    obtain ⟨y, hy, hy'⟩ := hc2
    have hxb : 1 - ε < ‖h x‖ := (h1 x (hUA hx) (hUn x hx)).resolve_left (not_lt.2 hx')
    have hya : ‖h y‖ < r + ε := (h1 y (hUA hy) (hUn y hy)).resolve_right (not_lt.2 hy')
    have himg : IsPreconnected ((fun z => ‖h z‖) '' U) :=
      hU.image _ (continuous_norm.comp_continuousOn (hd.continuousOn.mono hUA))
    obtain ⟨z, hz, e⟩ := himg.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
      (show r + ε ∈ Icc ‖h y‖ ‖h x‖ from ⟨hya.le, by linarith⟩)
    rcases h1 z (hUA hz) (hUn z hz) with h3 | h3
    · exact h3.ne e
    · have e' : ‖h z‖ = r + ε := e
      linarith
  have houter : ∀ ε, 0 < ε → r + ε < 1 - ε → ∃ b < 1, ∀ z ∈ Ann r 1, b < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε h2
    obtain ⟨a, b, ha, hb1, hab, -, hU⟩ := hcollar ε hε h2
    have hb0 : 0 ≤ b := hr0.le.trans (ha.le.trans hab)
    have hsubA : Ann b 1 ⊆ Ann r 1 := fun z hz => ⟨(ha.trans_le hab).trans hz.1, hz.2⟩
    rcases hU (Ann b 1) (Lib.RingGrowth.isPreconnected_ann hb0) hsubA (fun z hz h => not_lt.2 h.2 hz.1) with h3 | h3
    · exfalso
      have h4 : ∀ᶠ n in atTop, b < ‖zs n‖ := hz1.eventually (lt_mem_nhds hb1)
      have h5 : ∀ᶠ n in atTop, r + ε < ‖h (zs n)‖ := hh1.eventually (lt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (h4.and h5).exists
      exact lt_asymm hn2 (h3 _ ⟨hn1, (hzs n).2⟩)
    · exact ⟨b, hb1, fun z hz hzb => h3 z ⟨hzb, hz.2⟩⟩
  set ε0 : ℝ := (1 - r) / 4 with hε0
  have hε0p : 0 < ε0 := by rw [hε0]; linarith
  have hε02 : r + ε0 < 1 - ε0 := by rw [hε0]; linarith
  have hinner0 : ∃ a0, r < a0 ∧ ∀ z ∈ Ann r 1, ‖z‖ < a0 → ‖h z‖ < r + ε0 := by
    obtain ⟨a, b, ha, hb1, hab, h1, hU⟩ := hcollar ε0 hε0p hε02
    have ha1 : a < 1 := hab.trans_lt hb1
    have hsubA : Ann r a ⊆ Ann r 1 := fun z hz => ⟨hz.1, hz.2.trans ha1⟩
    have hpre : IsPreconnected (Ann r a) := isPreconnected_ring hr0 (hr0.trans ha)
    rcases hU (Ann r a) hpre hsubA (fun z hz h => not_lt.2 h.1 hz.2) with h3 | h3
    · exact ⟨a, ha, fun z hz hza => h3 z ⟨hz.1, hza⟩⟩
    exfalso
    -- then no point near the inner edge has a preimage
    have hKA : C a b ⊆ Ann r 1 := hCA _ _ ha hb1
    obtain ⟨a', b', ha', -, -, hK⟩ := hsub _ ((hCc a b).image_of_continuousOn (hd.continuousOn.mono hKA))
      (image_subset_iff.2 fun w hw => hb.mapsTo (hKA hw))
    obtain ⟨b1, hb11, hout⟩ := houter ε0 hε0p hε02
    set t : ℝ := (r + min a' (r + ε0)) / 2 with ht
    have htr : r < t := by
      have : r < min a' (r + ε0) := lt_min ha' (by linarith)
      rw [ht]; linarith
    have hta : t < a' := by
      have := min_le_left a' (r + ε0); rw [ht]; linarith
    have htε : t < r + ε0 := by
      have := min_le_right a' (r + ε0); rw [ht]; linarith
    have hwn : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans htr.le)]
    have hw : ((t : ℝ) : ℂ) ∈ Ann r 1 := ⟨by rw [hwn]; exact htr, by rw [hwn]; linarith⟩
    have hz := hkm hw
    have hhz := hkr _ hw
    rcases lt_or_ge ‖k t‖ a with h4 | h4
    · have := h3 _ ⟨hz.1, h4⟩
      rw [hhz, hwn] at this
      linarith
    rcases le_or_gt ‖k t‖ b with h5 | h5
    · have := (hK (mem_image_of_mem h (show k t ∈ C a b from ⟨h4, h5⟩))).1
      rw [hhz, hwn] at this
      linarith
    · have := (h1 _ hz fun h => not_lt.2 h.2 h5)
      rw [hhz, hwn] at this
      rcases this with h6 | h6
      · have h7 : IsPreconnected (Ann b 1) := Lib.RingGrowth.isPreconnected_ann (hr0.le.trans (ha.le.trans hab))
        have hsubB : Ann b 1 ⊆ Ann r 1 := fun z hz => ⟨(ha.trans_le hab).trans hz.1, hz.2⟩
        rcases hU (Ann b 1) h7 hsubB (fun z hz h => not_lt.2 h.2 hz.1) with h8 | h8
        · have h9 : ∀ᶠ n in atTop, b < ‖zs n‖ := hz1.eventually (lt_mem_nhds hb1)
          have h10 : ∀ᶠ n in atTop, r + ε0 < ‖h (zs n)‖ := hh1.eventually (lt_mem_nhds (by linarith))
          obtain ⟨n, hn1, hn2⟩ := (h9.and h10).exists
          exact lt_asymm hn2 (h8 _ ⟨hn1, (hzs n).2⟩)
        · have := h8 _ ⟨h5, hz.2⟩
          rw [hhz, hwn] at this
          linarith
      · linarith
  have hinner : ∀ ε, 0 < ε → ε < ε0 → ∃ a, r < a ∧ ∀ z ∈ Ann r 1, ‖z‖ < a → ‖h z‖ < r + ε := by
    intro ε hε hεε
    obtain ⟨a0, ha0, h0⟩ := hinner0
    obtain ⟨a, b, ha, hb1, hab, -, hU⟩ := hcollar ε hε (by linarith)
    set a1 := min a0 a with ha1d
    have ha1 : r < a1 := lt_min ha0 ha
    have ha11 : a1 < 1 := (min_le_right _ _).trans_lt (hab.trans_lt hb1)
    have hsubA : Ann r a1 ⊆ Ann r 1 := fun z hz => ⟨hz.1, hz.2.trans ha11⟩
    rcases hU (Ann r a1) (isPreconnected_ring hr0 (hr0.trans ha1)) hsubA
        (fun z hz h => not_lt.2 h.1 (hz.2.trans_le (min_le_right _ _))) with h3 | h3
    · exact ⟨a1, ha1, fun z hz hza => h3 z ⟨hz.1, hza⟩⟩
    exfalso
    set t : ℝ := (r + a1) / 2 with ht
    have htr : r < t := by rw [ht]; linarith
    have hta : t < a1 := by rw [ht]; linarith
    have hwn : ‖((t : ℝ) : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg (hr0.le.trans htr.le)]
    have hw : ((t : ℝ) : ℂ) ∈ Ann r a1 := ⟨by rw [hwn]; exact htr, by rw [hwn]; exact hta⟩
    have h4 := h3 _ hw
    have h5 := h0 _ (hsubA hw) (by rw [hwn]; exact hta.trans_le (min_le_left _ _))
    linarith
  set u : ℂ → ℂ := fun z => h z / z with hu
  have hz0 : ∀ z ∈ Ann r 1, z ≠ 0 := fun z hz h => by
    have := hz.1; rw [h, norm_zero] at this; linarith
  have hud : DifferentiableOn ℂ u (Ann r 1) := hd.div differentiableOn_id hz0
  have hh0 : ∀ z ∈ Ann r 1, h z ≠ 0 := fun z hz => hz0 _ (hb.mapsTo hz)
  -- the maximum principle on closed sub-rings
  have hmax : ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Ann r 1) → ∀ z0 ∈ Ann r 1, ∀ M : ℝ,
      (∀ a b, r < a → a < ‖z0‖ → ‖z0‖ < b → b < 1 → ∃ a' b', r < a' ∧ a' ≤ a ∧ b ≤ b' ∧ b' < 1 ∧
        ∀ z, ‖z‖ = a' ∨ ‖z‖ = b' → ‖F z‖ ≤ M) → ‖F z0‖ ≤ M := by
    intro F hF z0 hz0m M hM
    obtain ⟨a, ha, haz⟩ := exists_between hz0m.1
    obtain ⟨b, hzb, hb1⟩ := exists_between hz0m.2
    obtain ⟨a', b', ha', haa, hbb, hb', hbd⟩ := hM a b ha haz hzb hb1
    have hcl : closure (Ann a' b') ⊆ C a' b' := closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    have hdc : DiffContOnCl ℂ F (Ann a' b') := by
      refine ⟨hF.mono fun z hz => ⟨ha'.trans hz.1, hz.2.trans hb'⟩, ?_⟩
      exact hF.continuousOn.mono (hcl.trans (hCA _ _ ha' hb'))
    have hbdd : Bornology.IsBounded (Ann a' b') :=
      isBounded_ball.subset (show Ann a' b' ⊆ ball 0 b' from fun z hz => mem_ball_zero_iff.2 hz.2)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hdc (fun z hz => hbd z ?_)
      (subset_closure ⟨(haa.trans_lt haz), hzb.trans_le hbb⟩)
    rw [(hopen a' b').frontier_eq] at hz
    have h1 := hcl hz.1
    rcases h1.1.eq_or_lt with h2 | h2
    · exact Or.inl h2.symm
    rcases h1.2.eq_or_lt with h3 | h3
    · exact Or.inr h3
    exact absurd ⟨h2, h3⟩ hz.2
  have hun : ∀ z0 ∈ Ann r 1, ‖u z0‖ = 1 := by
    intro z0 hz0m
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun η hη => ?_
      refine hmax u hud z0 hz0m (1 + η) fun a b ha haz hzb hb1 => ?_
      set ε := min (ε0 / 2) (η * r) with hεd
      have hε : 0 < ε := lt_min (by linarith) (mul_pos hη hr0)
      obtain ⟨a1, ha1, hin⟩ := hinner ε hε ((min_le_left _ _).trans_lt (by linarith))
      set a' := min a ((r + a1) / 2) with ha'd
      set b' := max b (1 / (1 + η)) with hb'd
      have h1η : 1 / (1 + η) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have ha' : r < a' := lt_min ha (by linarith)
      have hb' : b' < 1 := max_lt hb1 h1η
      refine ⟨a', b', ha', min_le_left _ _, le_max_left _ _, hb', fun z hz => ?_⟩
      have haz' : a' < ‖z0‖ := (min_le_left _ _).trans_lt haz
      have hzb' : ‖z0‖ < b' := hzb.trans_le (le_max_left _ _)
      have hzA : z ∈ Ann r 1 := by
        rcases hz with e | e
        · exact ⟨by rw [e]; exact ha', by rw [e]; exact haz'.trans hz0m.2⟩
        · exact ⟨by rw [e]; exact hz0m.1.trans hzb', by rw [e]; exact hb'⟩
      have hzp : 0 < ‖z‖ := hr0.trans hzA.1
      show ‖h z / z‖ ≤ 1 + η
      rw [norm_div, div_le_iff₀ hzp]
      rcases hz with e | e
      · have h2 : ‖z‖ < a1 := by
          rw [e]
          exact (min_le_right _ _).trans_lt (by linarith)
        have h3 := hin z hzA h2
        have h4 : ε ≤ η * r := min_le_right _ _
        have h5 : η * r ≤ η * ‖z‖ := mul_le_mul_of_nonneg_left hzA.1.le hη.le
        nlinarith [hzA.1]
      · have h2 := (hb.mapsTo hzA).2
        have h3 : 1 / (1 + η) ≤ ‖z‖ := by rw [e]; exact le_max_right _ _
        rw [div_le_iff₀ (by linarith)] at h3
        linarith
    · have hFd : DifferentiableOn ℂ (fun z => z / h z) (Ann r 1) := differentiableOn_id.div hd hh0
      have hkey : ‖z0 / h z0‖ ≤ 1 := by
        refine le_of_forall_pos_le_add fun η hη => ?_
        refine hmax _ hFd z0 hz0m (1 + η) fun a b ha haz hzb hb1 => ?_
        set ε := min (ε0 / 2) (η / (1 + η)) with hεd
        have hε : 0 < ε := lt_min (by linarith) (div_pos hη (by linarith))
        have hεlt : ε < ε0 := (min_le_left _ _).trans_lt (by linarith)
        obtain ⟨b1, hb11, hout⟩ := houter ε hε (by linarith)
        set a' := min a (r + r * η) with ha'd
        set b' := max b ((max b1 r + 1) / 2) with hb'd
        have hbr : max b1 r < 1 := max_lt hb11 hr1
        have ha' : r < a' := lt_min ha (by have := mul_pos hr0 hη; linarith)
        have hb' : b' < 1 := max_lt hb1 (by linarith)
        refine ⟨a', b', ha', min_le_left _ _, le_max_left _ _, hb', fun z hz => ?_⟩
        have haz' : a' < ‖z0‖ := (min_le_left _ _).trans_lt haz
        have hzb' : ‖z0‖ < b' := hzb.trans_le (le_max_left _ _)
        have hzA : z ∈ Ann r 1 := by
          rcases hz with e | e
          · exact ⟨by rw [e]; exact ha', by rw [e]; exact haz'.trans hz0m.2⟩
          · exact ⟨by rw [e]; exact hz0m.1.trans hzb', by rw [e]; exact hb'⟩
        have hhp : 0 < ‖h z‖ := hr0.trans (hb.mapsTo hzA).1
        rw [norm_div, div_le_iff₀ hhp]
        rcases hz with e | e
        · have h2 : ‖z‖ ≤ r + r * η := by rw [e]; exact min_le_right _ _
          have h3 : (1 + η) * r ≤ (1 + η) * ‖h z‖ :=
            mul_le_mul_of_nonneg_left (hb.mapsTo hzA).1.le (by linarith)
          linarith
        · have h2 : b1 < ‖z‖ := by
            rw [e]
            refine lt_of_lt_of_le ?_ (le_max_right _ _)
            have := le_max_left b1 r
            linarith
          have h3 := hout z hzA h2
          have h4 : ε ≤ η / (1 + η) := min_le_right _ _
          have h5 : 1 ≤ (1 + η) * (1 - ε) := by
            rw [le_div_iff₀ (by linarith)] at h4
            nlinarith
          have h6 : (1 + η) * (1 - ε) ≤ (1 + η) * ‖h z‖ := mul_le_mul_of_nonneg_left h3.le (by linarith)
          linarith [hzA.2]
      have hz0p : 0 < ‖z0‖ := hr0.trans hz0m.1
      have hhp : 0 < ‖h z0‖ := hr0.trans (hb.mapsTo hz0m).1
      rw [norm_div, div_le_one hhp] at hkey
      show 1 ≤ ‖h z0 / z0‖
      rw [norm_div, le_div_iff₀ hz0p, one_mul]
      exact hkey
  have hpre : IsPreconnected (Ann r 1) := Lib.RingGrowth.isPreconnected_ann hr0.le
  rcases (hud.analyticOnNhd (hopen r 1)).is_constant_or_isOpen hpre with ⟨c, hc⟩ | ho
  · have hm : (((r + 1) / 2 : ℝ) : ℂ) ∈ Ann r 1 := by
      have hmn : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [hmn]; linarith, by rw [hmn]; linarith⟩
    refine ⟨c, by rw [← hc _ hm]; exact hun _ hm, fun z hz => ?_⟩
    have := hc z hz
    show h z = c * z
    rw [← this, hu]
    exact (div_mul_cancel₀ _ (hz0 z hz)).symm
  · exfalso
    have hm : (((r + 1) / 2 : ℝ) : ℂ) ∈ Ann r 1 := by
      have hmn : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by rw [hmn]; linarith, by rw [hmn]; linarith⟩
    set v := u (((r + 1) / 2 : ℝ) : ℂ) with hv
    have hvn : ‖v‖ = 1 := hun _ hm
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (ho _ Subset.rfl (hopen r 1)) v (mem_image_of_mem _ hm)
    have h1 : (1 + δ / 2 : ℝ) • v ∈ ball v δ := by
      rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul, hvn, mul_one,
        Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨z, hz, e⟩ := hball h1
    have h2 := hun z hz
    rw [e, norm_smul, hvn, mul_one, Real.norm_of_nonneg (by linarith)] at h2
    linarith

end IGBlueprint.Lib.GrownRigid
end
