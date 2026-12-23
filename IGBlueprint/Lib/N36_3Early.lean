import IGBlueprint.Lib.N36_3LateCurve
import IGBlueprint.Lib.N36_3Order
import IGBlueprint.Lib.N36_3Chord
import IGBlueprint.Lib.N36_3Agree
import IGBlueprint.Lib.N35_3SplitAt

/-!
# Node 36.3: large loops of the usual tree are eventually late

All but finitely many loops of a given size are completed by an excursion whose stem extends the
branch of probe `0` up to the cut time. A branch separated from probe `0` before the cut time stays
near the root. A branch not yet separated has the same opening gap up to the cut time, so its
non-late excursions all start at the last zero of the gap of probe `0`, and have one birth.

The one input which is not proved here is that probe branches agree (`PairAgree`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-! ### Curves -/

/-- A function which is constant on no interval has a strictly increasing clock. -/
theorem clock_strict {F : ℝ → Sph} (hF : ContinuousOn F I)
    (hnc : ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ c ∈ Icc a b, F c ≠ F a) :
    0 < Curve.clock (N5_2.rawOf F) 1 ∧ StrictMono (N4_3Rep.Phi (N5_2.rawOf F)) := by
  obtain ⟨c, hc, hne⟩ := hnc 0 (by simp) 1 (by simp) one_pos
  have hL : 0 < Curve.clock (N5_2.rawOf F) 1 :=
    N27_5.exit_clock_pos hF (a := c) (b := 0) hc (by simp) hne
  refine ⟨hL, fun a b hab => lt_of_le_of_ne (N4_3Rep.Phi_mono _ hab.le) fun e => ?_⟩
  obtain ⟨d, hd, hd'⟩ := hnc a a.2 b b.2 hab
  have hdI : d ∈ I := ⟨a.2.1.trans hd.1, hd.2.trans b.2.2⟩
  have hPd : N4_3Rep.Phi (N5_2.rawOf F) ⟨d, hdI⟩ = N4_3Rep.Phi (N5_2.rawOf F) a :=
    le_antisymm (e ▸ N4_3Rep.Phi_mono _ (show (⟨d, hdI⟩ : I) ≤ b from hd.2))
      (N4_3Rep.Phi_mono _ (show a ≤ (⟨d, hdI⟩ : I) from hd.1))
  have h1 := N5_2.run_Phi hF hL ⟨d, hdI⟩
  have h2 := N5_2.run_Phi hF hL a
  rw [hPd, h2] at h1
  exact hd' h1.symm

/-- A monotone reparametrisation of an initial part gives a prefix. -/
theorem ofFun_prefix {F G : ℝ → Sph} (hG : ContinuousOn G I)
    (hnc : ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ c ∈ Icc a b, G c ≠ G a) {ψ : ℝ → ℝ}
    (hψc : ContinuousOn ψ I) (hψm : MonotoneOn ψ I) (h0 : ψ 0 = 0) (h1 : 0 < ψ 1)
    (h1' : ψ 1 ≤ 1) (hFG : ∀ x ∈ I, F x = G (ψ x)) :
    (Curve.ofFun F).Prefix (Curve.ofFun G) := by
  obtain ⟨hL, hs⟩ := clock_strict hG hnc
  set y : I := ⟨ψ 1, h1.le, h1'⟩ with hy
  have hΦ : 0 < (N4_3Rep.Phi (N5_2.rawOf G) y : ℝ) := by
    have h := hs (show (0 : I) < y from h1)
    rw [N4_3Rep.Phi_zero _ hL] at h
    exact h
  refine ⟨_, (N4_3Rep.Phi (N5_2.rawOf G) y).2, ?_⟩
  rw [N1_1J.part0_Phi hG hL y hΦ]
  have hGc : ContinuousOn (fun x => G ((y : ℝ)*x)) I :=
    hG.comp (continuous_const.mul continuous_id).continuousOn
      fun x hx => unitInterval.mul_mem y.2 hx
  have hmap : ∀ x ∈ I, ψ x / ψ 1 ∈ I := fun x hx => by
    have hx0 : 0 ≤ ψ x := h0 ▸ hψm (by simp) hx hx.1
    have hx1 : ψ x ≤ ψ 1 := hψm hx (by simp) hx.2
    exact ⟨div_nonneg hx0 h1.le, (div_le_one h1).2 hx1⟩
  rw [← N5_2.ofFun_comp hGc hmap (hψc.div_const _)
    (fun a ha b hb hab => div_le_div_of_nonneg_right (hψm ha hb hab) h1.le)
    (by simp [h0]) (div_self h1.ne')]
  refine N5_2.ofFun_congr fun x hx => ?_
  show G ((y : ℝ) * (ψ x / ψ 1)) = F x
  rw [hy, hFG x hx]
  show G (ψ 1 * (ψ x / ψ 1)) = G (ψ x)
  rw [mul_div_cancel₀ _ h1.ne']

/-- A branch traces no interval in one point. -/
def Moves (f : ℝ≥0 → Sph) : Prop := ∀ s t : ℝ≥0, s < t → ∃ u ∈ Icc s t, f u ≠ f s

/-- Two monotone clocks of one curve which moves everywhere cannot separate. -/
theorem clock_apart {f : ℝ≥0 → Sph} (hf : Continuous f) (hm : Moves f) {γ δ : ℝ≥0 → ℝ≥0}
    {b c : ℝ≥0} (hbc : b < c) (hγ : ContinuousOn γ (Icc b c)) (hδ : MonotoneOn δ (Icc b c))
    (hb : δ b = γ b) (hlt : ∀ r ∈ Ioc b c, δ r < γ r)
    (he : ∀ r ∈ Icc b c, f (γ r) = f (δ r)) : False := by
  have hconst : ∀ s ∈ Icc b c, f (γ s) = f (γ b) := by
    intro s hs
    set A := Icc b s ∩ (fun r => f (γ r)) ⁻¹' {f (γ s)} with hAdef
    have hA : IsClosed A :=
      (hf.comp_continuousOn (hγ.mono (Icc_subset_Icc le_rfl hs.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have hbdd : BddBelow A := ⟨b, fun x hx => hx.1.1⟩
    have hr : sInf A ∈ A := hA.csInf_mem ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩ hbdd
    set r := sInf A with hrdef
    rcases eq_or_lt_of_le hr.1.1 with e | hbr
    · rw [e]
      exact hr.2.symm
    have hrc : r ≤ c := hr.1.2.trans hs.2
    have h1 : δ r < γ r := hlt r ⟨hbr, hrc⟩
    have h2 : γ b ≤ δ r := hb ▸ hδ ⟨le_rfl, hbc.le⟩ ⟨hbr.le, hrc⟩ hbr.le
    obtain ⟨r', hr', e⟩ := intermediate_value_Icc hbr.le
      (hγ.mono (Icc_subset_Icc le_rfl hrc)) ⟨h2, h1.le⟩
    have hr'r : r' < r := lt_of_le_of_ne hr'.2 fun e' => by
      rw [e'] at e
      exact h1.ne' e
    have hr'A : r' ∈ A := ⟨⟨hr'.1, hr'.2.trans hr.1.2⟩, by
      show f (γ r') = f (γ s)
      rw [e, ← he r ⟨hbr.le, hrc⟩]
      exact hr.2⟩
    exact absurd (csInf_le hbdd hr'A) hr'r.not_ge
  have hbc' : γ b < γ c :=
    hb ▸ lt_of_le_of_lt (hδ ⟨le_rfl, hbc.le⟩ ⟨hbc.le, le_rfl⟩ hbc.le) (hlt c ⟨hbc, le_rfl⟩)
  obtain ⟨v, hv, hne⟩ := hm (γ b) (γ c) hbc'
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc hbc.le hγ hv
  exact hne (e ▸ hconst s hs)

theorem clock_unique {f : ℝ≥0 → Sph} (hf : Continuous f) (hm : Moves f) {α β : ℝ≥0 → ℝ≥0}
    {T : ℝ≥0} (hα : ContinuousOn α (Icc 0 T)) (hβ : ContinuousOn β (Icc 0 T))
    (hαm : MonotoneOn α (Icc 0 T)) (hβm : MonotoneOn β (Icc 0 T)) (h0 : α 0 = β 0)
    (he : ∀ s ≤ T, f (α s) = f (β s)) : ∀ s ≤ T, α s = β s := by
  intro c hcT
  by_contra hne
  have hsub : Icc 0 c ⊆ Icc 0 T := Icc_subset_Icc le_rfl hcT
  set Z := Icc 0 c ∩ (fun r => (α r, β r)) ⁻¹' Set.diagonal ℝ≥0 with hZdef
  have hZ : IsClosed Z := ((hα.mono hsub).prodMk (hβ.mono hsub)).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_diagonal
  have hbdd : BddAbove Z := ⟨c, fun x hx => hx.1.2⟩
  have hb : sSup Z ∈ Z := hZ.csSup_mem ⟨0, ⟨le_rfl, bot_le⟩, h0⟩ hbdd
  set b := sSup Z with hbdef
  have heb : α b = β b := hb.2
  have hbc : b < c := lt_of_le_of_ne hb.1.2 fun e => hne (e ▸ heb)
  have hsub' : Icc b c ⊆ Icc 0 T := Icc_subset_Icc bot_le hcT
  have hne' : ∀ r ∈ Ioc b c, α r ≠ β r := fun r hr e =>
    hr.1.not_ge (le_csSup hbdd ⟨⟨bot_le, hr.2⟩, e⟩)
  have hsign : ∀ γ δ : ℝ≥0 → ℝ≥0, ContinuousOn γ (Icc b c) → ContinuousOn δ (Icc b c) →
      (∀ r ∈ Ioc b c, γ r ≠ δ r) → δ c < γ c → ∀ r ∈ Ioc b c, δ r < γ r := by
    intro γ δ hγ hδ hn hc r hr
    by_contra hle
    have hrc : Icc r c ⊆ Icc b c := Icc_subset_Icc hr.1.le le_rfl
    obtain ⟨x, hx, e⟩ := isPreconnected_Icc.intermediate_value₂ (left_mem_Icc.2 hr.2)
      (right_mem_Icc.2 hr.2) (hγ.mono hrc) (hδ.mono hrc) (not_lt.1 hle) hc.le
    exact hn x ⟨hr.1.trans_le hx.1, hx.2⟩ e
  rcases lt_or_gt_of_ne (hne' c ⟨hbc, le_rfl⟩) with h | h
  · exact clock_apart hf hm hbc (hβ.mono hsub') (hαm.mono hsub') heb
      (hsign β α (hβ.mono hsub') (hα.mono hsub') (fun r hr => (hne' r hr).symm) h)
      (fun r hr => (he r (hr.2.trans hcT)).symm)
  · exact clock_apart hf hm hbc (hα.mono hsub') (hβm.mono hsub') heb.symm
      (hsign α β (hα.mono hsub') (hβ.mono hsub') hne' h) (fun r hr => he r (hr.2.trans hcT))

theorem Moves.piece {f : ℝ≥0 → Sph} (hf : Moves f) {s t : ℝ≥0} (hst : s < t) :
    ∀ a ∈ I, ∀ b ∈ I, a < b →
      ∃ c ∈ Icc a b, f (s+(t-s)*c.toNNReal) ≠ f (s+(t-s)*a.toNNReal) := by
  intro a ha b hb hab
  have hd : 0 < t - s := tsub_pos_of_lt hst
  have hlt : s+(t-s)*a.toNNReal < s+(t-s)*b.toNNReal :=
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
      ((Real.toNNReal_lt_toNNReal_iff (ha.1.trans_lt hab)).2 hab) hd)
  obtain ⟨u, hu, hne⟩ := hf _ _ hlt
  have hsu : s ≤ u := le_self_add.trans hu.1
  have h1 : (t-s)*a.toNNReal ≤ u - s := le_tsub_of_add_le_left hu.1
  have h2 : u - s ≤ (t-s)*b.toNNReal := tsub_le_iff_left.2 hu.2
  set x : ℝ≥0 := (u-s)/(t-s) with hx
  have hx1 : a.toNNReal ≤ x := (le_div_iff₀ hd).2 (by rwa [mul_comm])
  have hx2 : x ≤ b.toNNReal := (div_le_iff₀ hd).2 (by rwa [mul_comm])
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · have := NNReal.coe_le_coe.2 hx1
    rwa [Real.coe_toNNReal _ ha.1] at this
  · have := NNReal.coe_le_coe.2 hx2
    rwa [Real.coe_toNNReal _ hb.1] at this
  · rw [Real.toNNReal_coe, hx, mul_div_cancel₀ _ hd.ne', add_tsub_cancel_of_le hsu]
    exact hne

/-! ### The disk and the half plane -/

theorem diskToHalf_start_zero (u : ℂ) : diskToHalf u (pt 0) = pt u := by
  change (if (0:ℂ) = 1 then pole else pt ((u - 0*star u)/(1-0))) = pt u
  rw [if_neg zero_ne_one]
  simp

/-! ### Availability -/

theorem available_of_preconnected {v w : Sph} {c : Curve} {t : ℝ} {S : Set Sph}
    (hS : IsPreconnected S) (hsub : S ⊆ half \ (c.part 0 t).trace) (hv : v ∈ S) (hw : w ∈ S) :
    availableTogether half v w c t := by
  have h := hS.subset_connectedComponentIn hv hsub
  exact ⟨(hsub hv).2, (hsub hw).2, _, ⟨v, hsub hv, rfl⟩, subset_closure (h hv),
    subset_closure (h hw)⟩

theorem preconnected_of_available {v w : Sph} {c : Curve} {t : ℝ} (hv : v ∈ half) (hw : w ∈ half)
    (h : availableTogether half v w c t) :
    ∃ S, IsPreconnected S ∧ S ⊆ half \ (c.part 0 t).trace ∧ v ∈ S ∧ w ∈ S := by
  obtain ⟨hvB, hwB, A, ⟨a, ha, rfl⟩, hvA, hwA⟩ := h
  set U := half \ (c.part 0 t).trace with hU
  set A := connectedComponentIn U a with hA
  have hsub : insert v (insert w A) ⊆ closure A :=
    insert_subset hvA (insert_subset hwA subset_closure)
  refine ⟨insert v (insert w A), isPreconnected_connectedComponentIn.subset_closure
    (fun x hx => mem_insert_of_mem _ (mem_insert_of_mem _ hx)) hsub,
    insert_subset ⟨hv, hvB⟩ (insert_subset ⟨hw, hwB⟩ (connectedComponentIn_subset _ _)),
    mem_insert _ _, mem_insert_of_mem _ (mem_insert _ _)⟩

/-- Two points joined off the curve stay joined for a little longer. -/
theorem available_open (c : Curve) {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) {t0 : ℝ} (ht0 : t0 ∈ I)
    (ht1 : t0 < 1) (h : availableTogether half (pt v) (pt w) c t0) :
    ∃ t ∈ Ioc t0 1, availableTogether half (pt v) (pt w) c t := by
  have hptH : ∀ x ∈ H, pt x ∈ half := fun x hx => mem_image_of_mem _ hx
  obtain ⟨S, hS, hSs, hvS, hwS⟩ := preconnected_of_available (hptH v hv) (hptH w hw) h
  have htr : ∀ t ∈ I, (c.part 0 t).trace = c.run '' Icc 0 t := fun t ht =>
    N15_1.trace_part c le_rfl ht.1 ht.2
  have hBc : IsClosed (c.part 0 t0).trace := by
    rw [htr t0 ht0]
    exact ((isCompact_Icc).image_of_continuousOn
      ((N1_2.continuousOn_run c).mono (Icc_subset_Icc le_rfl ht0.2))).isClosed
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set V := H ∩ (pt ⁻¹' (c.part 0 t0).trace)ᶜ with hV
  have hVo : IsOpen V := hHo.inter (hBc.preimage OnePoint.continuous_coe).isOpen_compl
  have hrange : S ⊆ range (pt : ℂ → Sph) := fun x hx =>
    let ⟨y, _, e⟩ := (hSs hx).1
    ⟨y, e⟩
  have hS' : IsPreconnected (pt ⁻¹' S) :=
    hS.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenMap_coe hrange
  have hS'V : pt ⁻¹' S ⊆ V := fun x hx => by
    obtain ⟨⟨y, hy, e⟩, hB⟩ := hSs hx
    exact ⟨OnePoint.coe_injective e ▸ hy, hB⟩
  set A := connectedComponentIn V v with hA
  have hvV : v ∈ V := hS'V hvS
  have hAo : IsOpen A := hVo.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.2 hvV
  have hwA : w ∈ A := hS'.subset_connectedComponentIn hvS hS'V hwS
  have hj := ((hAo.isConnected_iff_isPathConnected).1 hAc).joinedIn v
    (mem_connectedComponentIn hvV) w hwA
  set γ := hj.somePath with hγ
  set Γ := range γ with hΓ
  have hΓV : Γ ⊆ V := by
    rintro _ ⟨s, rfl⟩
    exact connectedComponentIn_subset _ _ (hj.somePath_mem s)
  have hΓc : IsCompact (pt '' Γ) :=
    (isCompact_range γ.continuous).image OnePoint.continuous_coe
  set F := Icc (0 : ℝ) 1 ∩ c.run ⁻¹' (pt '' Γ) with hF
  have hFc : IsClosed F :=
    (N1_2.continuousOn_run c).preimage_isClosed_of_isClosed isClosed_Icc hΓc.isClosed
  have hFt : ∀ x ∈ F, t0 < x := by
    rintro x ⟨hx, y, hy, e⟩
    by_contra hle
    push Not at hle
    refine (hΓV hy).2 ?_
    show pt y ∈ (c.part 0 t0).trace
    rw [e, htr t0 ht0]
    exact ⟨x, ⟨hx.1, hle⟩, rfl⟩
  have hex : ∃ t ∈ Ioc t0 1, ∀ x ∈ F, t < x := by
    by_cases hne : F.Nonempty
    · have hm : sInf F ∈ F := hFc.csInf_mem hne ⟨0, fun x hx => hx.1.1⟩
      have h1 := hFt _ hm
      have h2 : sInf F ≤ 1 := hm.1.2
      refine ⟨(t0 + sInf F)/2, ⟨by linarith, by linarith⟩, fun x hx => ?_⟩
      have := csInf_le (show BddBelow F from ⟨0, fun y hy => hy.1.1⟩) hx
      linarith
    · exact ⟨1, ⟨ht1, le_rfl⟩, fun x hx => (hne ⟨x, hx⟩).elim⟩
  obtain ⟨t, ht, htF⟩ := hex
  have htI : t ∈ I := ⟨ht0.1.trans ht.1.le, ht.2⟩
  refine ⟨t, ht, available_of_preconnected (S := pt '' Γ)
    ((isConnected_range γ.continuous).isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
    ?_ ⟨v, γ.source_mem_range, rfl⟩ ⟨w, γ.target_mem_range, rfl⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨hptH y (hΓV hy).1, fun hB => ?_⟩
  rw [htr t htI] at hB
  obtain ⟨x, hx, e⟩ := hB
  have hxF : x ∈ F := ⟨⟨hx.1, hx.2.trans ht.2⟩, y, hy, e.symm⟩
  exact (htF x hxF).not_ge hx.2

/-- A connected set off a small set, not joined to a far point, is small. -/
theorem cap_sub {B C : Set Sph} {ρ : ℝ} (hρ0 : 0 ≤ ρ) {v0 w : ℂ} (hv0 : v0 ∈ H) (hρ : ρ < ‖v0‖)
    (hB : B ⊆ pt '' closedBall 0 ρ) (hC : IsPreconnected C) (hCs : C ⊆ half \ B) (hw : pt w ∈ C)
    (hno : ∀ S, IsPreconnected S → S ⊆ half \ B → pt v0 ∈ S → pt w ∈ S → False) :
    C ⊆ pt '' closedBall 0 ρ := by
  set O := {v : ℂ | v ∈ H ∧ ρ < ‖v‖} with hO
  have hOp : IsPreconnected O := by
    set f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) with hf
    have e : f '' (Ioi ρ ×ˢ Ioo 0 π) = O := by
      ext v
      constructor
      · rintro ⟨⟨r, a⟩, ⟨hr, ha⟩, rfl⟩
        have hr0 : 0 < r := hρ0.trans_lt hr
        refine ⟨?_, ?_⟩
        · show 0 < ((r : ℂ) * Complex.exp (a * Complex.I)).im
          rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
          exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2)
        · show ρ < ‖(r : ℂ) * Complex.exp (a * Complex.I)‖
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr0.le]
          exact hr
      · rintro ⟨hv, hρv⟩
        have hv' : 0 < v.im := hv
        have h1 : 0 ≤ v.arg := Complex.arg_nonneg_iff.2 hv'.le
        have h2 : v.arg ≠ 0 := fun h => hv'.ne' (Complex.arg_eq_zero_iff.1 h).2
        have h3 : v.arg < π :=
          lt_of_le_of_ne (Complex.arg_le_pi v) fun h => hv'.ne' (Complex.arg_eq_pi_iff.1 h).2
        exact ⟨(‖v‖, v.arg), ⟨hρv, lt_of_le_of_ne h1 h2.symm, h3⟩,
          Complex.norm_mul_exp_arg_mul_I v⟩
    rw [← e]
    exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image f
      (by rw [hf]; fun_prop : Continuous f).continuousOn
  intro x hx
  obtain ⟨u, hu, rfl⟩ := (hCs hx).1
  refine ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => ?_), rfl⟩
  have hOB : pt '' O ⊆ half \ B := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨mem_image_of_mem _ hy.1, fun hyB => ?_⟩
    obtain ⟨y', hy', e⟩ := hB hyB
    rw [OnePoint.coe_injective e, mem_closedBall_zero_iff] at hy'
    exact hy.2.not_ge hy'
  have huO : pt u ∈ pt '' O := mem_image_of_mem _ ⟨hu, hlt⟩
  exact hno (C ∪ pt '' O)
    (hC.union _ hx huO (hOp.image _ OnePoint.continuous_coe.continuousOn))
    (union_subset hCs hOB) (Or.inr (mem_image_of_mem _ ⟨hv0, hρ⟩)) (Or.inl hw)

/-- The cap at the root in the half plane. -/
def rootCap (ρ : ℝ) : Set Sph := pt '' closedBall 0 ρ ∩ closure half

theorem isClosed_rootCap (ρ : ℝ) : IsClosed (rootCap ρ) :=
  ((isCompact_closedBall (0 : ℂ) ρ).image OnePoint.continuous_coe).isClosed.inter isClosed_closure

theorem diam_rootCap {ρ : ℝ} (hρ : 0 ≤ ρ) {A : Set Sph} (hA : A ⊆ rootCap ρ) :
    Metric.diam (toDisk '' A) ≤ 4*ρ := by
  have key : ∀ x ∈ toDisk '' A, dist x (-1) ≤ 2*ρ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨v, hv, rfl⟩, hcl⟩ := hA hx
    have him : 0 ≤ v.im := by
      have h1 : v ∈ closure H := by
        rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image]
        exact hcl
      have h2 : closure H ⊆ {w : ℂ | 0 ≤ w.im} :=
        closure_minimal (fun w (hw : 0 < w.im) => hw.le)
          (isClosed_le continuous_const Complex.continuous_im)
      exact h2 h1
    have h1 : (1 : ℝ) ≤ ‖v + Complex.I‖ := by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith)]
      linarith
    have h0 : v + Complex.I ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    have e : (v - Complex.I)/(v + Complex.I) - -1 = 2*v/(v + Complex.I) := by
      field_simp
      ring
    show dist ((v - Complex.I)/(v + Complex.I)) (-1) ≤ 2*ρ
    rw [dist_eq_norm, e, norm_div, norm_mul]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    have h3 := mem_closedBall_zero_iff.1 hv
    exact (div_le_self (by positivity) h1).trans (by linarith)
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun a ha b hb => ?_
  have h1 := dist_triangle_right a b (-1)
  linarith [key a ha, key b hb]

/-! ### Births -/

variable (K : ℝ) (w : Word) (i : ℕ) (z : SeedList) (h : HField)

theorem sameBirth_symm {a b : Excursion} (hab : sameBirthAt K w z h a b) :
    sameBirthAt K w z h b a := by
  obtain ⟨e, p, hp, h1, h2⟩ := hab
  exact ⟨e.symm, p, hp, h2, h1⟩

theorem sameBirth_trans {a b c : Excursion} (hab : sameBirthAt K w z h a b)
    (hac : sameBirthAt K w z h a c) : sameBirthAt K w z h b c := by
  obtain ⟨e, p, hp, h1, h2⟩ := hab
  obtain ⟨e', q, hq, h3, h4⟩ := hac
  have key : ∀ p q : Curve, p.Nontrivial → q.Nontrivial → p.Prefix (arcAt K w z h a) →
      q.Prefix (arcAt K w z h a) → p.Prefix q ∨ q.Prefix p := by
    rintro p q hp hq ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    have aux : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ((arcAt K w z h a).part 0 t).Nontrivial →
        ((arcAt K w z h a).part 0 s).Prefix ((arcAt K w z h a).part 0 t) := by
      intro s hs t ht hst hn
      have ht0 : 0 < t := by
        refine lt_of_le_of_ne ht.1 fun e0 => ?_
        obtain ⟨x, hx, y, hy, hne⟩ := hn
        rw [N15_1.trace_part _ le_rfl ht.1 ht.2, ← e0, Icc_self, image_singleton] at hx hy
        exact hne (hx.trans hy.symm)
      have hst' : s/t ∈ I := ⟨div_nonneg hs.1 ht.1, (div_le_one ht0).2 hst⟩
      refine ⟨s/t, hst', ?_⟩
      rw [N1_1.part_part _ ht hst', mul_div_cancel₀ _ ht0.ne']
    rcases le_total s t with hst | hst
    · exact Or.inl (aux s hs t ht hst hq)
    · exact Or.inr (aux t ht s hs hst hp)
  refine ⟨e.symm.trans e', ?_⟩
  rcases key p q hp hq h1 h3 with hpq | hqp
  · exact ⟨p, hp, h2, StrongMarkov.prefix_trans hpq h4⟩
  · exact ⟨q, hq, StrongMarkov.prefix_trans hqp h2, h4⟩

theorem completes_transfer {a b : Excursion} {l : Curve} (hab : sameBirthAt K w z h a b)
    (hl : completesAt K w i z h a l) : completesAt K w i z h b l := by
  obtain ⟨h1, h2, h3, h4⟩ := hl
  refine ⟨h1, h2, fun c hc hbc => h3 c hc ?_, fun p hp => ?_⟩
  · exact sameBirth_trans K w z h (sameBirth_symm K w z h hab) hbc
  · obtain ⟨c, hc, hac, hpc⟩ := h4 p hp
    exact ⟨c, hc, sameBirth_trans K w z h hab hac, hpc⟩

/-! ### One field -/

/-- What is used of one branch of the usual tree. -/
structure Branch (u : ℂ) (r : Radial) : Prop where
  life : r.life = ⊤
  valid : r.valid
  lim : Tendsto r.tip atTop (𝓝 0)
  cont : Continuous r.W
  start : r.W 0 = 2*u.arg
  early : EarlyGap r

/-- The point of the branch at time `t`. -/
def tipH (u : ℂ) (r : Radial) (t : ℝ≥0) : Sph := diskToHalf u (pt (r.tip t))

/-- The curve of the branch. -/
def branchCurve (u : ℂ) (r : Radial) : Curve := Curve.ofFun (branchFun u r)

theorem unitTime_zero : unitTime 0 = 0 := Subtype.ext (by simp [unitTime])

theorem unitTime_strict : StrictMono unitTime := fun a b hab => by
  show (a:ℝ)/(1+a) < (b:ℝ)/(1+b)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := NNReal.coe_lt_coe.2 hab
  nlinarith

/-- The time with a given point of the unit interval. -/
def timeOf (x : I) : ℝ≥0 := ((x:ℝ)/(1-x)).toNNReal

theorem unitTime_timeOf {x : I} (hx : (x:ℝ) < 1) : unitTime (timeOf x) = x := by
  refine Subtype.ext ?_
  have h0 : 0 ≤ (x:ℝ)/(1-x) := div_nonneg x.2.1 (by linarith)
  show (timeOf x : ℝ)/(1+timeOf x) = x
  rw [timeOf, Real.coe_toNNReal _ h0]
  have h1 : (1:ℝ)-x ≠ 0 := by linarith
  field_simp
  ring

theorem timeOf_strict {x y : I} (hxy : x < y) (hy : (y:ℝ) < 1) : timeOf x < timeOf y := by
  have hx : (x:ℝ) < 1 := lt_trans hxy hy
  refine unitTime_strict.lt_iff_lt.1 ?_
  rwa [unitTime_timeOf hx, unitTime_timeOf hy]

theorem timeOf_zero : timeOf 0 = 0 := by simp [timeOf]

theorem branchFun_unit (u : ℂ) (r : Radial) (t : ℝ≥0) :
    branchFun u r (unitTime t) = tipH u r t := by
  have h := branchFun_time u r t (x := 1) (by simp)
  rw [mul_one, Real.toNNReal_one, mul_one] at h
  exact h

variable {u : ℂ} {r : Radial}

theorem Branch.moves (g : Branch u r) (hu : u ∈ H) : Moves (tipH u r) := fun s t hst => by
  obtain ⟨v, hv, hne⟩ := tip_not_const g.life g.valid hst
  exact ⟨v, hv, fun e => hne (diskToHalf_pt_injective hu e)⟩

theorem Branch.moves_fun (g : Branch u r) (hu : u ∈ H) :
    ∀ a ∈ I, ∀ b ∈ I, a < b → ∃ c ∈ Icc a b, branchFun u r c ≠ branchFun u r a := by
  intro a ha b hb hab
  set m := (a+b)/2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hmI : m ∈ I := ⟨ha.1.trans ham.le, hmb.le.trans hb.2⟩
  have ha1 : a < 1 := hab.trans_le hb.2
  have hm1 : m < 1 := hmb.trans_le hb.2
  set s := timeOf ⟨a, ha⟩ with hs
  set t := timeOf ⟨m, hmI⟩ with ht
  have hst : s < t := timeOf_strict (show (⟨a, ha⟩ : I) < ⟨m, hmI⟩ from ham) hm1
  have es : unitTime s = ⟨a, ha⟩ := unitTime_timeOf ha1
  have et : unitTime t = ⟨m, hmI⟩ := unitTime_timeOf hm1
  obtain ⟨v, hv, hne⟩ := g.moves hu s t hst
  have h1 : a ≤ (unitTime v : ℝ) := by
    have h := unitTime_strict.monotone hv.1
    rw [es] at h
    exact h
  have h2 : (unitTime v : ℝ) ≤ m := by
    have h := unitTime_strict.monotone hv.2
    rw [et] at h
    exact h
  refine ⟨unitTime v, ⟨h1, h2.trans hmb.le⟩, ?_⟩
  have ea : branchFun u r a = tipH u r s := by
    have h := branchFun_unit u r s
    rwa [es] at h
  rw [branchFun_unit, ea]
  exact hne

/-- The clock of a branch is an order isomorphism, and reads its curve. -/
theorem Branch.clock (g : Branch u r) (hu : u ∈ H) :
    ∃ E : I ≃o I, (∀ x, (branchCurve u r).run (E x) = branchFun u r x) ∧
      ∀ x, E x = N4_3Rep.Phi (N5_2.rawOf (branchFun u r)) x := by
  have hFc := branchFun_continuousOn hu g.valid g.life g.lim
  obtain ⟨hL, hs⟩ := clock_strict hFc (g.moves_fun hu)
  refine ⟨StrictMono.orderIsoOfSurjective _ hs (N4_3Rep.Phi_surj _ hL), fun x => ?_, fun x => rfl⟩
  exact N5_2.run_Phi hFc hL x

/-- The piece up to a positive time in the clock. -/
theorem Branch.piece (g : Branch u r) (hu : u ∈ H) {E : I ≃o I}
    (hE : ∀ x, E x = N4_3Rep.Phi (N5_2.rawOf (branchFun u r)) x) {σ : ℝ≥0} (hσ : 0 < σ) :
    Curve.ofFun (fun x => diskToHalf u (pt (r.tip (0+(σ-0)*x.toNNReal)))) =
      (branchCurve u r).part 0 (E (unitTime σ)) := by
  rw [hE]
  exact (piece_eq hu g.valid g.life g.lim g.cont hσ).2

/-! ### The theorem -/

theorem early_small (h35 : type_of% @IGBlueprint.n35_3) (K : ℝ) (z : SeedList) (hK : narrow K)
    (hz : inHalf z)
    (hpair : ∀ᵐ h ∂(cleWord K).field K, ∀ p q, z p ≠ z q →
      PairAgree K (cleWord K) 2 h (z p) (z q))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ h ∂(cleWord K).field K, ∃ n,
      {l ∈ loopsAt K (cleWord K) 2 z h | δ ≤ Metric.diam (toDisk '' l.trace) ∧
        ∀ a, occursAt K (cleWord K) 2 z h a → completesAt K (cleWord K) 2 z h a l →
          ¬Late K z h n a}.Finite := by
  have hw := cle_branching K hK.1
  have hzH : ∀ q, z q ∈ H := fun q => hz.1.1 (mem_range_self q)
  have hid : StripChart id half (pt 0) pole := N17_2Close.stripChart_id
  have h1 : ∀ᵐ h ∂(cleWord K).field K, ∀ q,
      Branch (z q) (radialTarget K (cleWord K) (z q) h) := by
    refine ae_all_iff.2 fun q => ?_
    filter_upwards [cle_earlyGap h35 hK.1 hK.2 hw (hzH q) half _ _ id hid] with h hh
    obtain ⟨a, b, c, d, e, f⟩ := hh
    exact ⟨a, b, c, d, e, f⟩
  have h2 : ∀ᵐ h ∂(cleWord K).field K, ∀ q, pt (z q) ≠ pt (z 0) →
      agreeToSplit half (pt (z 0)) (pt (z q))
        (targetBranch K (cleWord K) (pt (z 0)) h) (targetBranch K (cleWord K) (pt (z q)) h) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : pt (z q) = pt (z 0)
    · exact ae_of_all _ fun _ h => absurd hq h
    have hcl : ∀ q, pt (z q) ∈ closure half := fun q => subset_closure ⟨_, hzH q, rfl⟩
    filter_upwards [(h35 K (cleWord K) hK.1 hw half _ _ id hid).2.2.2 (pt (z 0)) (hcl 0)
      (pt (z q)) (hcl q) hq] with h hh _
    have hmap : ∀ c : Curve, c.map id = c := fun c => N1_2.ofFun_run (N4_3Rep.hasRep c)
    simp only [id_eq, hmap] at hh
    exact hh
  filter_upwards [h1, h2, hpair] with h hg hag hpa
  set rr : ℕ → Radial := fun q => radialTarget K (cleWord K) (z q) h with hrr
  set B : ℕ → Curve := fun q => branchCurve (z q) (rr q) with hB
  choose E hE hEΦ using fun q => (hg q).clock (hzH q)
  have hrun0 : ∀ q, (B q).run 0 = pt 0 := fun q => by
    have h1 := hE q 0
    have e0 : E q 0 = 0 := le_antisymm
      (((E q).monotone (show (0:I) ≤ (E q).symm 0 from unitInterval.nonneg')).trans_eq
        ((E q).apply_symm_apply 0)) unitInterval.nonneg'
    rw [e0] at h1
    refine h1.trans ?_
    have h2 := branchFun_unit (z q) (rr q) 0
    rw [unitTime_zero] at h2
    rw [show ((0 : I) : ℝ) = 0 from rfl] at h2 ⊢
    rw [h2, tipH, N27_1.CapTrap.tip_zero (hg q).valid (hg q).life, (hg q).start]
    exact diskToHalf_start (hzH q)
  have hE0 : ∀ q, E q 0 = 0 := fun q => le_antisymm
    (((E q).monotone (show (0:I) ≤ (E q).symm 0 from unitInterval.nonneg')).trans_eq
      ((E q).apply_symm_apply 0)) unitInterval.nonneg'
  -- the two branches agree in the clock of their curves until they separate
  have hsplit : ∀ q, ∃ σ0 σq : I, 0 < (σ0:ℝ) ∧ 0 < (σq:ℝ) ∧
      (∀ x : I, (B 0).run ((σ0:ℝ)*x) = (B q).run ((σq:ℝ)*x)) ∧
      ((σ0:ℝ) < 1 → ¬availableTogether half (pt (z 0)) (pt (z q)) (B 0) σ0) ∧
      (pt (z q) ≠ pt (z 0) → ∀ t : ℝ, 0 ≤ t → t < σ0 →
        availableTogether half (pt (z 0)) (pt (z q)) (B 0) t) := by
    intro q
    by_cases hqq : pt (z q) = pt (z 0)
    · have e : z q = z 0 := OnePoint.coe_injective hqq
      have eB : B q = B 0 := by simp only [hB, hrr, e]
      exact ⟨1, 1, one_pos, one_pos, fun x => by rw [eB], fun h => (lt_irrefl _ h).elim,
        fun h => (h hqq).elim⟩
    have hb : ∀ p, p ≠ pt 0 → p ≠ pole → p ∈ half → targetBranch K (cleWord K) p h =
        interiorTarget K (cleWord K) (value p) h := fun p a b c => by
      rw [targetBranch, if_neg a, if_neg b, if_pos c]
    have hbr : ∀ j, targetBranch K (cleWord K) (pt (z j)) h =
        interiorTarget K (cleWord K) (z j) h := fun j => by
      refine hb _ (fun e => ?_) (OnePoint.coe_ne_infty _) ⟨_, hzH j, rfl⟩
      have h1 : z j = 0 := OnePoint.coe_injective e
      have h2 : 0 < (z j).im := hzH j
      rw [h1] at h2
      simp at h2
    have hh := hag q hqq
    rw [hbr 0, hbr q, interiorTarget, interiorTarget,
      path_map_eq (hzH 0) (hg 0).valid (hg 0).life (hg 0).lim,
      path_map_eq (hzH q) (hg q).valid (hg q).life (hg q).lim] at hh
    change (B 0).toSplit half (pt (z 0)) (pt (z q)) =
      (B q).toSplit half (pt (z 0)) (pt (z q)) at hh
    set S : Curve → Set ℝ := fun c =>
      insert (0:ℝ) {t ∈ I | availableTogether half (pt (z 0)) (pt (z q)) c t} with hS
    have hbdd : ∀ c, BddAbove (S c) := fun c => ⟨1, by
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.2⟩
    have hmem : ∀ c, sSup (S c) ∈ I := fun c =>
      ⟨le_csSup (hbdd c) (mem_insert _ _), csSup_le (insert_nonempty _ _) (by
        rintro x (rfl | hx)
        · exact zero_le_one
        · exact hx.1.2)⟩
    set σ0 := sSup (S (B 0)) with hσ0
    set σq := sSup (S (B q)) with hσq
    change (B 0).part 0 σ0 = (B q).part 0 σq at hh
    have h0 : 0 < σ0 := by
      obtain ⟨t, ht0, ht1, hav⟩ := available_early (B 0) (hrun0 0) (hzH 0) (hzH q)
      exact lt_of_lt_of_le ht0 (le_csSup (hbdd _) (mem_insert_of_mem _ ⟨⟨ht0.le, ht1⟩, hav⟩))
    have hrun : ∀ x : I, (B 0).run (σ0*x) = (B q).run (σq*x) := fun x => by
      rw [← N1_1.part_run (B 0) (hmem _) x.2, ← N1_1.part_run (B q) (hmem _) x.2, ← hσ0, ← hσq,
        hh]
    have hq0 : 0 < σq := by
      refine lt_of_le_of_ne (hmem (B q)).1 fun e => ?_
      set y := (E 0).symm ⟨σ0, hmem _⟩ with hy
      have hy0 : (0:ℝ) < y := by
        have h : (E 0).symm 0 < y := (E 0).symm.strictMono (show (0 : I) < ⟨σ0, hmem _⟩ from h0)
        have e0 : (E 0).symm 0 = 0 := by rw [OrderIso.symm_apply_eq, hE0]
        rwa [e0] at h
      obtain ⟨c, hc, hne⟩ := (hg 0).moves_fun (hzH 0) 0 (by simp) y y.2 hy0
      have hcI : c ∈ I := ⟨hc.1, hc.2.trans y.2.2⟩
      set v := E 0 ⟨c, hcI⟩ with hv
      have hvσ : (v:ℝ) ≤ σ0 := by
        have h : v ≤ E 0 y := (E 0).monotone (show (⟨c, hcI⟩ : I) ≤ y from hc.2)
        rw [hy, OrderIso.apply_symm_apply] at h
        exact h
      have hx : (v:ℝ)/σ0 ∈ I := ⟨div_nonneg v.2.1 h0.le, (div_le_one h0).2 hvσ⟩
      have h3 := hrun ⟨_, hx⟩
      rw [mul_div_cancel₀ _ h0.ne', ← e, zero_mul, hv, hE 0] at h3
      apply hne
      refine h3.trans ((hrun0 q).trans ?_)
      have h4 := hE 0 0
      rw [hE0] at h4
      exact (hrun0 0).symm.trans h4
    have hbefore : ∀ t : ℝ, 0 ≤ t → t < σ0 →
        availableTogether half (pt (z 0)) (pt (z q)) (B 0) t := fun t ht0 ht => by
      obtain ⟨t', ht', htt'⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) ht
      rcases ht' with rfl | ht'
      · exact absurd htt' ht0.not_gt
      exact N35_3.available_mono half _ _ (B 0) ht0 htt'.le ht'.1.2 ht'.2
    refine ⟨⟨σ0, hmem _⟩, ⟨σq, hmem _⟩, h0, hq0, hrun, fun h1 hav => ?_, fun _ => hbefore⟩
    obtain ⟨t, ht, hav'⟩ := available_open (B 0) (hzH 0) (hzH q) (hmem _) h1 hav
    exact ht.1.not_ge (le_csSup (hbdd _)
      (mem_insert_of_mem _ ⟨⟨(hmem (B 0)).1.trans ht.1.le, ht.2⟩, hav'⟩))
  -- choose the cut time
  set ρ := min (δ/8) (‖z 0‖/2) with hρ
  have hz0 : 0 < ‖z 0‖ := norm_pos_iff.2 fun e => by
    have : 0 < (z 0).im := hzH 0
    rw [e] at this
    simp at this
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρz : ρ < ‖z 0‖ := (min_le_right _ _).trans_lt (by linarith)
  have hcut : Tendsto (fun n => cutTime K z h n) atTop (𝓝 0) := by
    refine NNReal.tendsto_coe.1 (Metric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (cutTime_small K z h (hg 0).early hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [NNReal.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    exact (hN n hn).2
  have hu : Tendsto (fun n => unitTime (cutTime K z h n)) atTop (𝓝 0) := by
    refine tendsto_subtype_rng.2 ?_
    have hc : Tendsto (fun n => (cutTime K z h n : ℝ)) atTop (𝓝 0) := NNReal.tendsto_coe.2 hcut
    have h := hc.div (tendsto_const_nhds.add hc : Tendsto (fun n => 1 + (cutTime K z h n : ℝ))
      atTop (𝓝 (1+0))) (by norm_num)
    rwa [zero_div] at h
  have hsmall : ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s → s ≤ (E 0 (unitTime (cutTime K z h n)) : ℝ) →
      (B 0).run s ∈ pt '' closedBall 0 ρ := by
    have hO : IsOpen (pt '' ball (0 : ℂ) ρ) := OnePoint.isOpenMap_coe _ isOpen_ball
    have h0 : (B 0).run 0 ∈ pt '' ball (0 : ℂ) ρ := by
      rw [hrun0]
      exact mem_image_of_mem _ (mem_ball_self hρ0)
    have hnhd : ∀ᶠ s in 𝓝[I] (0 : ℝ), (B 0).run s ∈ pt '' ball (0 : ℂ) ρ :=
      ((N1_2.continuousOn_run (B 0)) 0 (by simp)).eventually (hO.mem_nhds h0)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hnhd
    have hp : Tendsto (fun n => (E 0 (unitTime (cutTime K z h n)) : ℝ)) atTop (𝓝 0) := by
      have h := ((E 0).toHomeomorph.continuous.tendsto 0).comp hu
      have e : (E 0).toHomeomorph 0 = 0 := hE0 0
      rw [e] at h
      exact (continuous_subtype_val.tendsto _).comp h
    filter_upwards [hp.eventually (gt_mem_nhds hε)] with n hn s hs0 hs
    have hsI : s ∈ I := ⟨hs0, hs.trans (E 0 _).2.2⟩
    have : (B 0).run s ∈ pt '' ball (0 : ℂ) ρ := hsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hs.trans_lt hn, hsI⟩
    exact image_mono ball_subset_closedBall this
  obtain ⟨n, hn, hn0, -⟩ := (hsmall.and (cutTime_small K z h (hg 0).early one_pos)).exists
  refine ⟨n, Set.Subsingleton.finite ?_⟩
  set σ := cutTime K z h n with hσ
  set pn := E 0 (unitTime σ) with hpn
  have hpn0 : 0 < (pn:ℝ) := by
    have h : E 0 0 < pn := (E 0).strictMono (show (0 : I) < unitTime σ by
      rw [← unitTime_zero]; exact unitTime_strict hn0)
    rw [hE0] at h
    exact h
  have hpn1 : (pn:ℝ) < 1 := by
    have h1 : (unitTime σ : ℝ) < 1 := by
      show (σ:ℝ)/(1+σ) < 1
      exact (div_lt_one (by positivity)).2 (by linarith)
    have h : pn < E 0 1 := (E 0).strictMono (show unitTime σ < 1 from h1)
    exact lt_of_lt_of_le (show (pn:ℝ) < (E 0 1 : ℝ) from h) (E 0 1).2.2
  -- the gap of probe 0 up to the cut time
  obtain ⟨hyc, hy0, -, -⟩ := (hg 0).early
  have hgap0 : ∀ t, gapAt (rr 0) 2 t = openGap (rr 0) t := fun _ => rfl
  have hn1 : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
  have h2π : 1/((n:ℝ)+1) < fullTurn := by
    have h1 : 1/((n:ℝ)+1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have h2 : (1:ℝ) < fullTurn := by
      have := Real.pi_gt_three
      show (1:ℝ) < 2*π
      linarith
    linarith
  have hσval : openGap (rr 0) σ = 1/((n:ℝ)+1) := by
    have hcl : IsClosed {s | gapAt (rr 0) 2 s = 1/((n:ℝ)+1)} := isClosed_eq hyc continuous_const
    have hne : {s | gapAt (rr 0) 2 s = 1/((n:ℝ)+1)}.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro e
      have h : σ = 0 := by
        show sInf {s | gapAt (rr 0) 2 s = 1/((n:ℝ)+1)} = 0
        rw [e, NNReal.sInf_empty]
      exact hn0.ne' h
    exact hcl.csInf_mem hne (OrderBot.bddBelow _)
  have hle : ∀ t ≤ σ, openGap (rr 0) t ≤ 1/((n:ℝ)+1) := by
    intro t ht
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc (bot_le (a := t)) hyc.continuousOn
      (show 1/((n:ℝ)+1) ∈ Icc (openGap (rr 0) 0) (openGap (rr 0) t) by
        rw [hy0]; exact ⟨hn1.le, hlt.le⟩)
    have h1 : σ ≤ s := csInf_le (OrderBot.bddBelow _) hsv
    have h2 : s = t := le_antisymm hs.2 (ht.trans h1)
    rw [h2] at hsv
    exact hlt.ne' hsv
  set Z := {t : ℝ≥0 | t ≤ σ ∧ openGap (rr 0) t = 0} with hZ
  set s0 := sSup Z with hs0
  have hZb : BddAbove Z := ⟨σ, fun t ht => ht.1⟩
  have hs0Z : s0 ∈ Z :=
    (isClosed_Iic.inter (isClosed_eq hyc continuous_const)).csSup_mem
      ⟨0, mem_Iic.2 bot_le, hy0⟩ hZb
  have hs0σ : s0 < σ := lt_of_le_of_ne hs0Z.1 fun e => by
    have := hs0Z.2
    rw [e, hσval] at this
    exact hn1.ne' this
  set P := pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ s0 σ with hP
  set Stem := (B 0).part 0 (E 0 (unitTime s0)) with hStem
  -- arcs of branches separated before the cut time stay near the root
  have hnear : ∀ q, ∀ σ0 σq : I, 0 < (σ0:ℝ) → 0 < (σq:ℝ) →
      (∀ x : I, (B 0).run ((σ0:ℝ)*x) = (B q).run ((σq:ℝ)*x)) →
      ((σ0:ℝ) < 1 → ¬availableTogether half (pt (z 0)) (pt (z q)) (B 0) σ0) →
      (σ0:ℝ) ≤ pn → ∀ t : ℝ≥0, tipH (z q) (rr q) t ∈ rootCap ρ := by
    intro q σ0 σq h0 hq0 hrun hsep hle0 t
    have hcl : ∀ t : ℝ≥0, tipH (z q) (rr q) t ∈ closure half := fun t =>
      diskToHalf_mem (hzH q) (norm_tip_le (hg q).life (hg q).valid t)
    refine ⟨?_, hcl t⟩
    have hBq : ∀ x : I, (x:ℝ) ≤ σq → (B q).run x ∈ pt '' closedBall 0 ρ := fun x hx => by
      have hxI : (x:ℝ)/σq ∈ I := ⟨div_nonneg x.2.1 hq0.le, (div_le_one hq0).2 hx⟩
      have h1 := hrun ⟨_, hxI⟩
      rw [mul_div_cancel₀ _ hq0.ne'] at h1
      rw [← h1]
      refine hn _ (mul_nonneg h0.le hxI.1) (le_trans ?_ hle0)
      exact mul_le_of_le_one_right h0.le hxI.2
    set x := unitTime t with hx
    have hxrun : tipH (z q) (rr q) t = (B q).run (E q x) := by
      rw [hE q, hx, branchFun_unit]
    rcases le_or_gt (E q x : ℝ) σq with hle' | hgt
    · rw [hxrun]
      exact hBq _ hle'
    set y := (E q).symm σq with hy
    have hEy : E q y = σq := (E q).apply_symm_apply _
    have hyx : y < x := by
      refine (E q).lt_iff_lt.1 ?_
      rw [hEy]
      exact hgt
    have hx1 : (x:ℝ) < 1 := by
      show (t:ℝ)/(1+t) < 1
      exact (div_lt_one (by positivity)).2 (by linarith)
    have hy1 : (y:ℝ) < 1 := lt_trans (show (y:ℝ) < x from hyx) hx1
    set τ := timeOf y with hτ
    have hτy : unitTime τ = y := unitTime_timeOf hy1
    have hτt : τ < t := unitTime_strict.lt_iff_lt.1 (by rw [hτy, ← hx]; exact hyx)
    have hσ0lt : (σ0:ℝ) < 1 := hle0.trans_lt hpn1
    have hgen : ∀ s : ℝ≥0, diskGenerated (rr q).W s := fun s =>
      (hg q).valid.2 s (by rw [(hg q).life]; exact ENNReal.coe_lt_top)
    set T := (B 0).part 0 σ0 with hT
    have hTq : T.trace = tipH (z q) (rr q) '' Icc 0 τ := by
      rw [hT, N15_1.trace_part _ le_rfl σ0.2.1 σ0.2.2]
      ext p
      constructor
      · rintro ⟨s, hs, rfl⟩
        have hsI : s/(σ0:ℝ) ∈ I := ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 hs.2⟩
        have h1 := hrun ⟨_, hsI⟩
        rw [mul_div_cancel₀ _ h0.ne'] at h1
        set v : I := ⟨(σq:ℝ)*(s/σ0), unitInterval.mul_mem σq.2 hsI⟩ with hv
        have hvσ : v ≤ σq := mul_le_of_le_one_right σq.2.1 hsI.2
        set a := (E q).symm v with ha
        have hay : a ≤ y := (E q).symm.monotone hvσ
        have ha1 : (a:ℝ) < 1 := lt_of_le_of_lt (show (a:ℝ) ≤ y from hay) hy1
        refine ⟨timeOf a, ⟨bot_le, unitTime_strict.le_iff_le.1 ?_⟩, ?_⟩
        · rw [unitTime_timeOf ha1, hτy]
          exact hay
        · rw [h1, ← branchFun_unit, unitTime_timeOf ha1, ← hE q, ha, OrderIso.apply_symm_apply]
      · rintro ⟨s, hs, rfl⟩
        set v := E q (unitTime s) with hv
        have hvσ : (v:ℝ) ≤ σq := by
          have h : v ≤ E q y := (E q).monotone (hτy ▸ unitTime_strict.monotone hs.2)
          rw [hEy] at h
          exact h
        have hvI : (v:ℝ)/σq ∈ I := ⟨div_nonneg v.2.1 hq0.le, (div_le_one hq0).2 hvσ⟩
        have h1 := hrun ⟨_, hvI⟩
        rw [mul_div_cancel₀ _ hq0.ne'] at h1
        have h2 : (B q).run v = tipH (z q) (rr q) s := by rw [hv, hE q, branchFun_unit]
        exact ⟨_, ⟨mul_nonneg h0.le hvI.1, mul_le_of_le_one_right h0.le hvI.2⟩, h1.trans h2⟩
    set C := (fun v => diskToHalf (z q) (pt v)) '' radialDomain (rr q).W τ with hC
    have hdisk : Continuous fun v : ℂ => diskToHalf (z q) (pt v) :=
      (N59_2.diskToHalf_continuous (hzH q)).comp OnePoint.continuous_coe
    have hdom : radialDomain (rr q).W τ =
        connectedComponentIn (D \ radialTip (rr q).W '' Icc 0 τ) 0 := (hgen τ).2.2.2.2.2
    have h0dom : (0:ℂ) ∈ radialDomain (rr q).W τ := by
      obtain ⟨-, -, hbij, -, -, -⟩ := hgen τ
      have hx0 := hbij.mapsTo (show (0:ℂ) ∈ D from mem_ball_self one_pos)
      rw [hdom] at hx0 ⊢
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hx0⟩)
    have hCp : IsPreconnected C := by
      rw [hC, hdom]
      exact isPreconnected_connectedComponentIn.image _ hdisk.continuousOn
    have hCs : C ⊆ half \ T.trace := by
      rintro _ ⟨v, hv, rfl⟩
      rw [hdom] at hv
      have hv' := connectedComponentIn_subset _ _ hv
      have hvn : ‖v‖ < 1 := mem_ball_zero_iff.1 hv'.1
      refine ⟨diskToHalf_mem_half (hzH q) hvn, fun hvT => ?_⟩
      rw [hTq] at hvT
      obtain ⟨s, hs, e⟩ := hvT
      exact hv'.2 ⟨s, hs, diskToHalf_pt_injective (hzH q) e⟩
    have hzq : pt (z q) ∈ C := ⟨0, h0dom, diskToHalf_start_zero (z q)⟩
    have hCρ : C ⊆ pt '' closedBall 0 ρ := by
      refine cap_sub hρ0.le (hzH 0) hρz ?_ hCp hCs hzq fun S hS hSs hS0 hSq => ?_
      · rw [hT, N15_1.trace_part _ le_rfl σ0.2.1 σ0.2.2]
        rintro _ ⟨s, hs, rfl⟩
        exact hn s hs.1 (hs.2.trans hle0)
      · exact hsep hσ0lt (available_of_preconnected hS hSs hS0 hSq)
    have htC : tipH (z q) (rr q) t ∈ closure C := by
      have h1 : (rr q).tip t ∈ closure (radialDomain (rr q).W t) := by
        have hcis : cis ((rr q).W t) ∈ closure D := by
          rw [show D = ball (0:ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
          exact (Complex.norm_exp_ofReal_mul_I _).le
        exact (hgen t).2.2.1.mapsTo.closure_of_continuousOn (hgen t).1 hcis
      have h2 : radialDomain (rr q).W t ⊆ radialDomain (rr q).W τ := by
        rw [(hgen t).2.2.2.2.2, hdom]
        exact connectedComponentIn_mono 0 (diff_subset_diff_right
          (image_mono (Icc_subset_Icc le_rfl hτt.le)))
      show diskToHalf (z q) (pt ((rr q).tip t)) ∈ closure C
      exact map_mem_closure (f := fun v => diskToHalf (z q) (pt v)) hdisk (closure_mono h2 h1)
        (mapsTo_image _ _)
    exact closure_minimal hCρ
      ((isCompact_closedBall (0 : ℂ) ρ).image OnePoint.continuous_coe).isClosed htC
  -- branches not yet separated: their non late excursions have one birth
  have hfar : ∀ b, occursAt K (cleWord K) 2 z h b → ¬Late K z h n b →
      ∀ σ0 σq : I, 0 < (σ0:ℝ) → 0 < (σq:ℝ) →
      (∀ x : I, (B 0).run ((σ0:ℝ)*x) = (B b.index).run ((σq:ℝ)*x)) →
      (pt (z b.index) ≠ pt (z 0) → ∀ t : ℝ, 0 ≤ t → t < σ0 →
        availableTogether half (pt (z 0)) (pt (z b.index)) (B 0) t) →
      (pn:ℝ) < σ0 → stemAt K (cleWord K) z h b = Stem ∧ P.Prefix (arcAt K (cleWord K) z h b) := by
    intro b hb hbl σ0 σq h0 hq0 hrun hbef hlt
    set q := b.index with hq
    set m : I := ⟨((pn:ℝ)+σ0)/2, by constructor <;> linarith [pn.2.1, σ0.2.2]⟩ with hm
    have hm1 : (m:ℝ) < 1 := by
      show ((pn:ℝ)+σ0)/2 < 1
      linarith [σ0.2.2]
    set y := (E 0).symm m with hy
    have hpm : pn < m := by
      show (pn:ℝ) < ((pn:ℝ)+σ0)/2
      linarith
    have hy1 : (y:ℝ) < 1 := by
      have h : y < (E 0).symm 1 := (E 0).symm.strictMono (show m < 1 from hm1)
      exact lt_of_lt_of_le (show (y:ℝ) < ((E 0).symm 1 : ℝ) from h) ((E 0).symm 1).2.2
    set T := timeOf y with hT
    have hTy : unitTime T = y := unitTime_timeOf hy1
    have hσT : σ < T := by
      refine unitTime_strict.lt_iff_lt.1 ?_
      rw [hTy]
      refine (E 0).lt_iff_lt.1 ?_
      rw [hy, OrderIso.apply_symm_apply]
      exact hpm
    have hx : ∀ t : ℝ≥0, t ≤ T → (E 0 (unitTime t) : ℝ)/σ0 ∈ I ∧
        (E 0 (unitTime t) : ℝ)/σ0 < 1 := fun t ht => by
      have h1 : E 0 (unitTime t) ≤ m := by
        have h := (E 0).monotone (unitTime_strict.monotone ht)
        rwa [hTy, hy, OrderIso.apply_symm_apply] at h
      have h2 : (E 0 (unitTime t) : ℝ) < σ0 :=
        lt_of_le_of_lt (show (E 0 (unitTime t) : ℝ) ≤ ((pn:ℝ)+σ0)/2 from h1) (by linarith)
      exact ⟨⟨div_nonneg (E 0 _).2.1 h0.le, (div_le_one h0).2 h2.le⟩, (div_lt_one h0).2 h2⟩
    set v : ℝ≥0 → I := fun t => ⟨(σq:ℝ) * min 1 ((E 0 (unitTime t) : ℝ)/σ0),
      unitInterval.mul_mem σq.2 ⟨le_min zero_le_one (div_nonneg (E 0 _).2.1 h0.le),
        min_le_left _ _⟩⟩ with hv
    set θ : ℝ≥0 → ℝ≥0 := fun t => timeOf ((E q).symm (v t)) with hθ
    have hvval : ∀ t ≤ T, (v t : ℝ) = σq * ((E 0 (unitTime t) : ℝ)/σ0) := fun t ht => by
      show (σq:ℝ) * min 1 _ = _
      rw [min_eq_right (hx t ht).2.le]
    have hv1 : ∀ t ≤ T, (((E q).symm (v t) : I) : ℝ) < 1 := fun t ht => by
      have h1 : (v t : ℝ) < 1 := by
        rw [hvval t ht]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (hx t ht).2 hq0)
          (by rw [mul_one]; exact σq.2.2)
      have h : (E q).symm (v t) < (E q).symm 1 := (E q).symm.strictMono (show v t < 1 from h1)
      exact lt_of_lt_of_le (show (((E q).symm (v t) : I) : ℝ) < ((E q).symm 1 : ℝ) from h)
        ((E q).symm 1).2.2
    have hθu : ∀ t ≤ T, E q (unitTime (θ t)) = v t := fun t ht => by
      rw [hθ]
      show E q (unitTime (timeOf ((E q).symm (v t)))) = v t
      rw [unitTime_timeOf (hv1 t ht), OrderIso.apply_symm_apply]
    have heq : ∀ t ≤ T, tipH (z 0) (rr 0) t = tipH (z q) (rr q) (θ t) := fun t ht => by
      have h1 := hrun ⟨_, (hx t ht).1⟩
      rw [mul_div_cancel₀ _ h0.ne', hE 0, branchFun_unit] at h1
      refine h1.trans ?_
      rw [← branchFun_unit, ← hE q, hθu t ht, hvval t ht]
    have hθm : StrictMonoOn θ (Icc 0 T) := fun s hs t ht hst => by
      have h1 : v s < v t := by
        show (v s : ℝ) < v t
        rw [hvval s hs.2, hvval t ht.2]
        refine mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ?_ h0) hq0
        exact (E 0).strictMono (unitTime_strict hst)
      exact timeOf_strict ((E q).symm.strictMono h1) (hv1 t ht.2)
    have hθ0 : θ 0 = 0 := by
      have h1 : v 0 = 0 := Subtype.ext (by
        rw [hvval 0 (bot_le), unitTime_zero, hE0]
        simp)
      have h2 : (E q).symm 0 = 0 := by rw [OrderIso.symm_apply_eq, hE0]
      show timeOf ((E q).symm (v 0)) = 0
      rw [h1, h2, timeOf_zero]
    have hθc : ContinuousOn θ (Icc 0 T) := by
      have hvc : Continuous v := by
        refine Continuous.subtype_mk (continuous_const.mul (continuous_const.min
          (Continuous.div_const ?_ _))) _
        refine continuous_subtype_val.comp ((E 0).toHomeomorph.continuous.comp ?_)
        refine Continuous.subtype_mk ?_ _
        exact NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
          fun t => by positivity
      have hyc' : Continuous fun t => (((E q).symm (v t) : I) : ℝ) :=
        continuous_subtype_val.comp ((E q).symm.toHomeomorph.continuous.comp hvc)
      refine continuous_real_toNNReal.comp_continuousOn
        (hyc'.continuousOn.div (continuous_const.sub hyc').continuousOn fun t ht => ?_)
      have := hv1 t ht.2
      exact (sub_pos.2 this).ne'
    have hgaps : ∀ t ≤ σ, (gapAt (rr 0) 2 t = 0 ↔ gapAt (rr q) 2 (θ t) = 0) ∧
        (gapAt (rr 0) 2 t = fullTurn ↔ gapAt (rr q) 2 (θ t) = fullTurn) := by
      obtain ⟨σ', hσc, hσm, hσ0', hσp⟩ : ∃ σ' : ℝ≥0 → ℝ≥0, ContinuousOn σ' (Icc 0 T) ∧
          MonotoneOn σ' (Icc 0 T) ∧ σ' 0 = 0 ∧
          ∀ s ≤ T, tipH (z 0) (rr 0) s = tipH (z q) (rr q) (σ' s) ∧
            (gapAt (rr 0) 2 s = 0 ↔ gapAt (rr q) 2 (σ' s) = 0) ∧
            (gapAt (rr 0) 2 s = fullTurn ↔ gapAt (rr q) 2 (σ' s) = fullTurn) := by
        by_cases hqq : z q = z 0
        · have e : rr q = rr 0 := by simp only [hrr, hqq]
          refine ⟨id, continuousOn_id, monotoneOn_id, rfl, fun s _ => ?_⟩
          rw [e, hqq]
          exact ⟨rfl, Iff.rfl, Iff.rfl⟩
        have hqq' : pt (z q) ≠ pt (z 0) := fun e => hqq (OnePoint.coe_injective e)
        have hav : availableTogether half (pt (z 0)) (pt (z q)) (B 0) m :=
          hbef hqq' m m.2.1 (show ((pn:ℝ)+σ0)/2 < σ0 by linarith)
        have hH : ∀ j, pt (z j) ∈ half := fun j => ⟨_, hzH j, rfl⟩
        obtain ⟨S, hS, hSsub, hv0, hvq⟩ := preconnected_of_available (hH 0) (hH q) hav
        have hsub : pos K (cleWord K) h (z 0) '' Icc 0 T ⊆ (B 0).run '' Icc 0 (m:ℝ) := by
          rintro _ ⟨s, hs, rfl⟩
          have h1 : E 0 (unitTime s) ≤ m := by
            have h := (E 0).monotone (unitTime_strict.monotone hs.2)
            rwa [hTy, hy, OrderIso.apply_symm_apply] at h
          refine ⟨E 0 (unitTime s), ⟨(E 0 _).2.1, h1⟩, ?_⟩
          rw [hE 0, branchFun_unit]
          rfl
        have hcomp : pt (z q) ∈ connectedComponentIn
            (half \ pos K (cleWord K) h (z 0) '' Icc 0 T) (pt (z 0)) := by
          have hS' : S ⊆ half \ pos K (cleWord K) h (z 0) '' Icc 0 T := by
            intro x hx
            refine ⟨(hSsub hx).1, fun hx' => (hSsub hx).2 ?_⟩
            rw [N15_1.trace_part _ le_rfl m.2.1 m.2.2]
            exact hsub hx'
          exact hS.subset_connectedComponentIn hv0 hS' hvq
        obtain ⟨σ', hσc, hσm, hσ0', hσp⟩ := hpa 0 q (fun e => hqq e.symm) T hcomp
        exact ⟨σ', hσc, hσm, hσ0', fun s hs => ⟨(hσp s hs).1, (hσp s hs).2.1, (hσp s hs).2.2.1⟩⟩
      have hθσ : ∀ s ≤ T, θ s = σ' s :=
        clock_unique (continuous_branch (hzH q) (hg q).life (hg q).valid)
          ((hg q).moves (hzH q)) hθc hσc hθm.monotoneOn hσm (by rw [hθ0, hσ0'])
          (fun s hs => (heq s hs).symm.trans (hσp s hs).1)
      intro t ht
      have htT : t ≤ T := ht.trans hσT.le
      rw [hθσ t htT]
      exact (hσp t htT).2
    have hσmem : σ ∈ Icc 0 T := ⟨bot_le, hσT.le⟩
    have hbs : 0 < b.s := turn_start_pos (hg q).early hb
    have hst : b.s < b.t := hb.1
    have hstem : stemAt K (cleWord K) z h b = (B q).part 0 (E q (unitTime b.s)) :=
      (hg q).piece (hzH q) (hEΦ q) hbs
    -- the part of probe 0 up to a time, in the clock of the other branch
    have hpart : ∀ t : ℝ≥0, t ≤ T → 0 < t →
        (B 0).part 0 (E 0 (unitTime t)) = (B q).part 0 (E q (unitTime (θ t))) := fun t ht ht0 => by
      have h1 := (hg 0).piece (hzH 0) (hEΦ 0) ht0
      have hθt : 0 < θ t := by
        rw [← hθ0]
        exact hθm ⟨le_rfl, bot_le⟩ ⟨bot_le, ht⟩ ht0
      have h2 := (hg q).piece (hzH q) (hEΦ q) hθt
      have hxI := (hx t ht).1
      have e1 : (B 0).part 0 (E 0 (unitTime t)) =
          ((B 0).part 0 σ0).part 0 ((E 0 (unitTime t) : ℝ)/σ0) := by
        rw [N1_1.part_part _ σ0.2 hxI, mul_div_cancel₀ _ h0.ne']
      have e2 : (B q).part 0 (E q (unitTime (θ t))) =
          ((B q).part 0 σq).part 0 ((E 0 (unitTime t) : ℝ)/σ0) := by
        rw [N1_1.part_part _ σq.2 hxI, hθu t ht, hvval t ht]
      have e3 : (B 0).part 0 σ0 = (B q).part 0 σq := by
        refine N5_2.ofFun_congr fun x hx' => ?_
        simp only [sub_zero, zero_add]
        exact hrun ⟨x, hx'⟩
      rw [e1, e2, e3]
    have hbsθ : b.s < θ σ := by
      by_contra hcon
      push Not at hcon
      apply hbl
      have h1 : (B q).part 0 (E q (unitTime (θ σ))) =
          pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 σ := by
        rw [← hpart σ hσT.le hn0]
        exact ((hg 0).piece (hzH 0) (hEΦ 0) hn0).symm
      set a1 := (E q (unitTime (θ σ)) : ℝ) with ha1
      set a2 := (E q (unitTime b.s) : ℝ) with ha2
      have h12 : a1 ≤ a2 := (E q).monotone (unitTime_strict.monotone hcon)
      have h20 : 0 < a2 := by
        have h : E q 0 < E q (unitTime b.s) := (E q).strictMono (by
          rw [← unitTime_zero]
          exact unitTime_strict hbs)
        rw [hE0] at h
        exact h
      have hr : a1/a2 ∈ I := ⟨div_nonneg (E q _).2.1 h20.le, (div_le_one h20).2 h12⟩
      refine ⟨a1/a2, hr, ?_⟩
      rw [hstem, ← h1, N1_1.part_part _ (E q _).2 hr, ← ha2, mul_div_cancel₀ _ h20.ne']
    obtain ⟨c, hc, hcs⟩ := intermediate_value_Icc (bot_le (a := σ))
      (hθc.mono (Icc_subset_Icc le_rfl hσT.le))
      (show b.s ∈ Icc (θ 0) (θ σ) by rw [hθ0]; exact ⟨bot_le, hbsθ.le⟩)
    have hcσ : c < σ := lt_of_le_of_ne hc.2 fun e => by
      rw [e] at hcs
      exact hbsθ.ne' hcs
    have hc0 : 0 < c := by
      refine pos_iff_ne_zero.2 fun e => ?_
      rw [e, hθ0] at hcs
      exact hbs.ne hcs
    have hb0 : gapAt (rr q) 2 b.s = 0 ∧ gapAt (rr q) 2 b.t = fullTurn := by
      rcases hb.2.1 with h | ⟨h, -⟩
      · exact h
      · have h1 : gapAt (rr 0) 2 c = fullTurn := (hgaps c hc.2).2.2 (by rw [hcs]; exact h)
        rw [hgap0] at h1
        have := hle c hc.2
        linarith
    have hc_zero : openGap (rr 0) c = 0 := (hgaps c hc.2).1.2 (by rw [hcs]; exact hb0.1)
    have hmono : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → θ s ≤ θ t := fun s t hst ht =>
      hθm.monotoneOn ⟨bot_le, hst.trans ht⟩ ⟨bot_le, ht⟩ hst
    have hθσt : θ σ < b.t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨d, hd, hds⟩ := intermediate_value_Icc (bot_le (a := σ))
        (hθc.mono (Icc_subset_Icc le_rfl hσT.le))
        (show b.t ∈ Icc (θ 0) (θ σ) by rw [hθ0]; exact ⟨bot_le, hcon⟩)
      have h1 : gapAt (rr 0) 2 d = fullTurn :=
        (hgaps d hd.2).2.2 (by rw [hds]; exact hb0.2)
      rw [hgap0] at h1
      have := hle d hd.2
      linarith
    have hcs0 : c = s0 := by
      refine le_antisymm (le_csSup hZb ⟨hc.2, hc_zero⟩) (le_of_not_gt fun hlt' => ?_)
      have h1 : b.s < θ s0 := hcs ▸ hθm ⟨bot_le, hc.2.trans hσT.le⟩
        ⟨bot_le, hs0Z.1.trans hσT.le⟩ hlt'
      have h2 : θ s0 < b.t := (hmono _ _ hs0Z.1 hσT.le).trans_lt hθσt
      have h3 := (hb.2.2 (θ s0) ⟨h1, h2⟩).1
      have h4 : gapAt (rr q) 2 (θ s0) = 0 := (hgaps s0 hs0Z.1).1.1 hs0Z.2
      exact h3.ne' h4
    rw [hcs0] at hcs hc0
    refine ⟨?_, ?_⟩
    · rw [hstem, hStem, ← hcs]
      exact (hpart s0 (hs0Z.1.trans hσT.le) hc0).symm
    have hw1 : b.s < θ σ := hbsθ
    have hwlen : 0 < b.t - b.s := tsub_pos_of_lt hst
    have hcontb : Continuous fun x : ℝ => tipH (z q) (rr q) (b.s+(b.t-b.s)*x.toNNReal) :=
      (continuous_branch (hzH q) (hg q).life (hg q).valid).comp
        (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
    set ω : ℝ → ℝ≥0 := fun x => s0+(σ-s0)*x.toNNReal with hω
    have hωm : ∀ x ∈ I, s0 ≤ ω x ∧ ω x ≤ σ := fun x hx => by
      refine ⟨le_self_add, ?_⟩
      have h1 : x.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hx.2
      calc ω x ≤ s0 + (σ-s0)*1 := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 bot_le)
        _ = σ := by rw [mul_one, add_tsub_cancel_of_le hs0Z.1]
    have hωc : Continuous ω :=
      continuous_const.add (continuous_const.mul continuous_real_toNNReal)
    have hωmono : Monotone ω := fun x y hxy =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.toNNReal_le_toNNReal hxy) bot_le)
    have hω0 : ω 0 = s0 := by simp [hω]
    have hω1 : ω 1 = σ := by
      simp only [hω, Real.toNNReal_one, mul_one]
      exact add_tsub_cancel_of_le hs0Z.1
    set ψ : ℝ → ℝ := fun x => ((θ (ω x) : ℝ) - b.s)/((b.t:ℝ) - b.s) with hψ
    have hlen : (0:ℝ) < (b.t:ℝ) - b.s := sub_pos.2 (NNReal.coe_lt_coe.2 hst)
    have hrange : ∀ x ∈ I, b.s ≤ θ (ω x) ∧ θ (ω x) ≤ θ σ := fun x hx =>
      ⟨hcs ▸ hmono _ _ (hωm x hx).1 ((hωm x hx).2.trans hσT.le),
        hmono _ _ (hωm x hx).2 hσT.le⟩
    show (Curve.ofFun fun x => tipH (z 0) (rr 0) (ω x)).Prefix
      (Curve.ofFun fun x => tipH (z q) (rr q) (b.s+(b.t-b.s)*x.toNNReal))
    refine ofFun_prefix hcontb.continuousOn (((hg q).moves (hzH q)).piece hst) (ψ := ψ)
      ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 : ContinuousOn (fun x => θ (ω x)) I :=
        hθc.comp hωc.continuousOn fun x hx => ⟨bot_le, (hωm x hx).2.trans hσT.le⟩
      exact ((NNReal.continuous_coe.comp_continuousOn h1).sub continuousOn_const).div_const _
    · intro x hx y' hy' hxy
      refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) hlen.le
      exact NNReal.coe_le_coe.2 (hmono _ _ (hωmono hxy) ((hωm y' hy').2.trans hσT.le))
    · simp only [hψ, hω0, hcs, sub_self, zero_div]
    · simp only [hψ, hω1]
      exact div_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hw1)) hlen
    · simp only [hψ, hω1]
      exact (div_le_one hlen).2 (sub_le_sub_right (NNReal.coe_le_coe.2 hθσt.le) _)
    · intro x hx
      show tipH (z 0) (rr 0) (ω x) = tipH (z q) (rr q) (b.s+(b.t-b.s)*(ψ x).toNNReal)
      rw [heq _ ((hωm x hx).2.trans hσT.le)]
      congr 1
      have h1 : 0 ≤ ψ x :=
        div_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (hrange x hx).1)) hlen.le
      apply NNReal.coe_injective
      rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ h1, NNReal.coe_sub hst.le, hψ]
      dsimp only
      rw [mul_div_cancel₀ _ hlen.ne']
      ring
  -- two exceptional loops are equal
  have hPn : P.Nontrivial := by
    have h := arc_nontrivial K (cleWord K) z h ⟨0, s0, σ⟩ hz ⟨(hg 0).life, (hg 0).valid⟩ hs0σ
    exact h
  have hwit : ∀ l ∈ {l ∈ loopsAt K (cleWord K) 2 z h | δ ≤ Metric.diam (toDisk '' l.trace) ∧
        ∀ a, occursAt K (cleWord K) 2 z h a → completesAt K (cleWord K) 2 z h a l →
          ¬Late K z h n a},
      ∃ b, completesAt K (cleWord K) 2 z h b l ∧ stemAt K (cleWord K) z h b = Stem ∧
        P.Prefix (arcAt K (cleWord K) z h b) := by
    rintro l ⟨⟨a, ha, hal⟩, hdiam, hnl⟩
    by_contra hno
    have hsub : ∀ b, occursAt K (cleWord K) 2 z h b → sameBirthAt K (cleWord K) z h a b →
        (arcAt K (cleWord K) z h b).trace ⊆ rootCap ρ := by
      intro b hb hab
      have hbl : ¬Late K z h n b := fun hL => hnl a ha hal (by
        show Curve.Prefix _ (stemAt K (cleWord K) z h a)
        rw [hab.1]
        exact hL)
      obtain ⟨σ0, σq, h0, hq0, hrun, hsep, hbef⟩ := hsplit b.index
      rcases lt_or_ge (pn:ℝ) σ0 with hlt | hle0
      · obtain ⟨e1, e2⟩ := hfar b hb hbl σ0 σq h0 hq0 hrun hbef hlt
        exact absurd ⟨b, completes_transfer K (cleWord K) 2 z h hab hal, e1, e2⟩ hno
      have hh := hnear b.index σ0 σq h0 hq0 hrun hsep hle0
      have hc : Continuous fun x : ℝ =>
          tipH (z b.index) (rr b.index) (b.s+(b.t-b.s)*x.toNNReal) :=
        (continuous_branch (hzH _) (hg _).life (hg _).valid).comp
          (continuous_const.add (continuous_const.mul continuous_real_toNNReal))
      have htr : (arcAt K (cleWord K) z h b).trace =
          (fun x : ℝ => tipH (z b.index) (rr b.index) (b.s+(b.t-b.s)*x.toNNReal)) '' I :=
        N5_2.trace_ofFun hc.continuousOn
      rw [htr]
      rintro _ ⟨x, -, rfl⟩
      exact hh _
    have hlt : l.trace ⊆ rootCap ρ := by
      refine trace_subset_of_strict (isClosed_rootCap ρ) hal.2.1 fun p hp => ?_
      obtain ⟨b, hb, hab, hpb⟩ := hal.2.2.2 p hp
      exact (trace_prefix_subset hpb).trans (hsub b hb hab)
    have h1 := hdiam.trans (diam_rootCap hρ0.le hlt)
    have h2 : ρ ≤ δ/8 := min_le_left _ _
    linarith
  intro l hl l' hl'
  obtain ⟨b, hbl, hbs, hbP⟩ := hwit l hl
  obtain ⟨b', hbl', hbs', hbP'⟩ := hwit l' hl'
  have hbb : sameBirthAt K (cleWord K) z h b' b :=
    ⟨hbs'.trans hbs.symm, P, hPn, hbP', hbP⟩
  exact completion_unique K (cleWord K) 2 z h b l l' hbl
    (completes_transfer K (cleWord K) 2 z h hbb hbl')

end IGBlueprint.Lib.N36_3
