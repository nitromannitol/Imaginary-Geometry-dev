import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N62_7FinLft
import IGBlueprint.Lib.N60_3FinJoi

/-!
# Node 64.4: lifts of a curve to the cover

`Lft z c F`: the function `F` lifts the curve `c` to the cover from `z`. `Lft.join`: lifts of a join. `Lft.unique`: two lifts of one curve with the
same end have the same image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_ne up_inj ex_up Clk Clocked exists_clocked ofFun_congr)
open IGBlueprint.Lib.N59_2Fin (wc ex continuousAt_wc coverOut_eq_iff coverOut_of_ne coverOut_of_eq mob)
open IGBlueprint.Lib.N60_3Fin (cat cat_l cat_r join_fun)

/-- The logarithmic coordinate of a point of the cover. -/
def lg (x : Sph) : ℂ := Complex.I * wc x

theorem up_lg {x : Sph} (hx : x ≠ pt 0) : up (lg x) = x := by
  conv_rhs => rw [N59_2Fin.eq_exchange hx]
  unfold up lg
  congr 2
  linear_combination -wc x * Complex.I_sq

theorem lg_up (T : ℂ) : lg (up T) = T := up_inj (up_lg (up_ne T))

theorem lg_cont {F : ℝ → Sph} {S : Set ℝ} (hF : ContinuousOn F S) (h : ∀ s ∈ S, F s ≠ pt 0) : ContinuousOn (fun s => lg (F s)) S :=
  fun s hs => (continuousAt_const.mul (continuousAt_wc (h s hs))).comp_continuousWithinAt (f := F) (g := fun x => Complex.I * wc x) (hF s hs)

theorem cover_ne {z : ℂ} (hz : z ∈ H) {x : Sph} (hx : x ≠ pt 0) : coverOut (-z⁻¹) x ≠ pt z := fun h => by
  obtain ⟨hu, hzu⟩ := N62_7Fin.dual_seed hz
  by_cases h1 : ex x = 1
  · rw [coverOut_of_eq hu hx h1] at h; exact OnePoint.infty_ne_coe _ h
  · rw [coverOut_of_ne hu hx h1] at h
    have h2 : mob (-z⁻¹) (ex x) = z := OnePoint.coe_injective h
    unfold mob at h2
    rw [hzu] at h2
    have h3 := add_eq_left.1 h2
    have h4 : (N59_2Fin.kap (-z⁻¹) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (N59_2Fin.kap_pos hu).ne') Complex.I_ne_zero
    rcases div_eq_zero_iff.1 ((mul_eq_zero.1 h3).resolve_left h4) with h5 | h5
    · exact Complex.exp_ne_zero _ h5
    · exact h1 (by linear_combination -h5)

/-- Two continuous lifts of one function agree if they agree at one point. -/
theorem lift_eq {z : ℂ} (hz : z ∈ H) {F G : ℝ → Sph} {S : Set ℝ} (hS : IsPreconnected S) (hF : ContinuousOn F S) (hG : ContinuousOn G S)
    (hF0 : ∀ s ∈ S, F s ≠ pt 0) (hG0 : ∀ s ∈ S, G s ≠ pt 0) (h : ∀ s ∈ S, coverOut (-z⁻¹) (F s) = coverOut (-z⁻¹) (G s))
    {a : ℝ} (ha : a ∈ S) (hab : F a = G a) : ∀ s ∈ S, F s = G s := by
  obtain ⟨n, hn⟩ := InteractingSLE.Sec7.exists_int_eqOn_of_exp_eq hS (lg_cont hF hF0) (lg_cont hG hG0) fun s hs =>
    (coverOut_eq_iff (N62_7Fin.dual_seed hz).1 (hF0 s hs) (hG0 s hs)).1 (h s hs)
  have h0 : (n : ℂ) * (2 * π * Complex.I) = 0 := by
    have := hn a ha; rw [hab] at this; linear_combination -this
  intro s hs
  have h1 := hn s hs
  rw [h0, add_zero] at h1
  rw [← up_lg (hF0 s hs), ← up_lg (hG0 s hs)]
  exact congrArg up h1

/-- `F` is a lift of the curve `c`. Only its start may be at the seed. -/
structure Lft (z : ℂ) (c : Curve) (F : ℝ → Sph) : Prop where
  cont : ContinuousOn F (Icc 0 1)
  proj : ContinuousOn (fun s => coverOut (-z⁻¹) (F s)) (Icc 0 1)
  eq : c = Curve.ofFun fun s => coverOut (-z⁻¹) (F s)
  ne : ∀ s ∈ Ioc (0:ℝ) 1, F s ≠ pt 0

variable {z : ℂ} {c c' : Curve} {F G : ℝ → Sph}

/-- The lift does not change while the clock of the curve stands. -/
theorem Lft.fib (hz : z ∈ H) (h : Lft z c F) {φ : ℝ → ℝ} (hφ : Clocked (fun s => coverOut (-z⁻¹) (F s)) φ) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hab : a ≤ b) (e : φ a = φ b) : F b = F a := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hc : ∀ s ∈ Icc a b, coverOut (-z⁻¹) (F s) = coverOut (-z⁻¹) (F a) := fun s hs => by
    have h1 : φ s = φ a := le_antisymm (e ▸ hφ.mono (hsub hs) hb hs.2) (hφ.mono ha (hsub hs) hs.1)
    have h2 := hφ.run s (hsub hs)
    have h3 := hφ.run a ha
    rw [← h2, ← h3, h1]
  by_cases h0 : F a = pt 0
  · have ha0 : a = 0 := by
      by_contra hne; exact h.ne a ⟨lt_of_le_of_ne ha.1 (Ne.symm hne), ha.2⟩ h0
    rw [h0]
    by_contra hne
    have h1 := hc b ⟨hab, le_rfl⟩
    rw [h0, N62_7Fin.cover_zero hz] at h1
    exact cover_ne hz hne h1
  · refine lift_eq hz (G := fun _ => F a) isPreconnected_Icc (h.cont.mono hsub) continuousOn_const (fun s hs => ?_) (fun _ _ => h0) hc
      ⟨le_rfl, hab⟩ rfl b ⟨hab, le_rfl⟩
    rcases ha.1.eq_or_lt with h1 | h1
    · rcases hs.1.eq_or_lt with h2 | h2
      · rw [← h2]; exact h0
      · exact h.ne s ⟨h1 ▸ h2, hs.2.trans hb.2⟩
    · exact h.ne s ⟨h1.trans_le hs.1, hs.2.trans hb.2⟩

/-- The lift in the clock of the curve. -/
theorem Lft.descend (hz : z ∈ H) (h : Lft z c F) : ∃ F' : ℝ → Sph, ContinuousOn F' (Icc 0 1) ∧ (∀ t ∈ Icc (0:ℝ) 1, coverOut (-z⁻¹) (F' t) = c.run t) ∧
    (∀ t ∈ Ioc (0:ℝ) 1, F' t ≠ pt 0) ∧ F' 1 = F 1 ∧ F' '' Icc 0 1 = F '' Icc 0 1 := by
  obtain ⟨φ, hφ⟩ := exists_clocked h.proj
  choose! ι hι hιe using fun t (ht : t ∈ Icc (0:ℝ) 1) => hφ.surj ht
  have key : ∀ u ∈ Icc (0:ℝ) 1, F (ι (φ u)) = F u := fun u hu => by
    have h1 := hι _ (hφ.maps hu)
    have h2 := hιe _ (hφ.maps hu)
    rcases le_total (ι (φ u)) u with h3 | h3
    · exact (h.fib hz hφ h1 hu h3 h2).symm
    · exact h.fib hz hφ hu h1 h3 h2.symm
  have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun t => F (ι t), ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · refine continuousOn_iff_isClosed.2 fun S hS => ?_
    obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 h.cont S hS
    refine ⟨φ '' (C ∩ Icc 0 1), ((isCompact_Icc.inter_left hC).image_of_continuousOn (hφ.cont.mono inter_subset_right)).isClosed, ?_⟩
    ext t
    constructor
    · rintro ⟨h1, ht⟩
      have h2 : ι t ∈ F ⁻¹' S ∩ Icc 0 1 := ⟨h1, hι t ht⟩
      rw [hCe] at h2
      exact ⟨⟨ι t, h2, hιe t ht⟩, ht⟩
    · rintro ⟨⟨u, hu, rfl⟩, ht⟩
      refine ⟨?_, ht⟩
      rw [← hCe] at hu
      show F (ι (φ u)) ∈ S
      rw [key u hu.2]; exact hu.1
  · have h1 := hφ.run _ (hι t ht)
    rw [hιe t ht, ← h.eq] at h1; exact h1.symm
  · have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
    refine h.ne _ ⟨lt_of_le_of_ne (hι t ht').1 fun h0 => ?_, (hι t ht').2⟩
    have := hιe t ht'
    rw [← h0, hφ.zero] at this
    exact ht.1.ne this
  · have := key 1 h01; rwa [hφ.one] at this
  · ext x
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨_, hι t ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨φ u, hφ.maps hu, key u hu⟩

/-- **Two lifts with the same end have the same image.** -/
theorem Lft.unique (hz : z ∈ H) (h : Lft z c F) (h' : Lft z c G) (e : F 1 = G 1) : F '' Icc 0 1 = G '' Icc 0 1 := by
  obtain ⟨F', a1, a2, a3, a4, a5⟩ := h.descend hz
  obtain ⟨G', b1, b2, b3, b4, b5⟩ := h'.descend hz
  have h1 : ∀ s ∈ Ioc (0:ℝ) 1, F' s = G' s := lift_eq hz isPreconnected_Ioc (a1.mono Ioc_subset_Icc_self) (b1.mono Ioc_subset_Icc_self) a3 b3
    (fun s hs => (a2 s (Ioc_subset_Icc_self hs)).trans (b2 s (Ioc_subset_Icc_self hs)).symm) (a := 1) ⟨one_pos, le_rfl⟩ (a4.trans (e.trans b4.symm))
  have h0 : F' 0 = G' 0 := by
    have hm : (𝓝[Ioc 0 1] (0:ℝ)).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
    have c1 := (a1 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_mono (0:ℝ) (Ioc_subset_Icc_self (a := (0:ℝ)) (b := 1)))
    have c2 := (b1 0 ⟨le_rfl, zero_le_one⟩).tendsto.mono_left (nhdsWithin_mono (0:ℝ) (Ioc_subset_Icc_self (a := (0:ℝ)) (b := 1)))
    exact tendsto_nhds_unique (c1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using h1 s hs)) c2
  rw [← a5, ← b5]
  refine image_congr fun s hs => ?_
  rcases hs.1.eq_or_lt with h2 | h2
  · rw [← h2]; exact h0
  · exact h1 s ⟨h2, hs.2⟩

theorem cat_cont (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (h : F 1 = G 0) : ContinuousOn (cat F G) (Icc 0 1) := by
  have h1 : ContinuousOn (cat F G) (Icc 0 (1/2)) := by
    refine (hF.comp (f := fun t : ℝ => 2*t) (by fun_prop) fun t ht => ?_).congr fun t ht => cat_l F G ht.2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : ContinuousOn (cat F G) (Icc (1/2) 1) := by
    refine (hG.comp (f := fun t : ℝ => 2*t-1) (by fun_prop) fun t ht => ?_).congr fun t ht => ?_
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rcases ht.1.eq_or_lt with h3 | h3
      · rw [← h3, cat_l F G le_rfl]; norm_num; exact h
      · exact cat_r F G h3
  rw [← Icc_union_Icc_eq_Icc (a := (0:ℝ)) (b := 1/2) (c := 1) (by norm_num) (by norm_num)]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

theorem cat_image (F G : ℝ → Sph) (h : F 1 = G 0) : cat F G '' Icc 0 1 = F '' Icc 0 1 ∪ G '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_or_gt t (1/2) with h1 | h1
    · rw [cat_l F G h1]; exact .inl ⟨2*t, ⟨by linarith [ht.1], by linarith⟩, rfl⟩
    · rw [cat_r F G h1]; exact .inr ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨t/2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [cat_l F G (by linarith [ht.2])]; congr 1; ring
    · rcases ht.1.eq_or_lt with h1 | h1
      · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [cat_l F G le_rfl, ← h1]; norm_num; exact h
      · refine ⟨(t+1)/2, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [cat_r F G (by linarith)]; congr 1; ring

/-- **The lift of a join.** -/
theorem Lft.join (h : Lft z c F) (h' : Lft z c' G) (e : F 1 = G 0) : Lft z (c.join c') (cat F G) := by
  have h1 : (fun s => coverOut (-z⁻¹) (cat F G s)) = cat (fun s => coverOut (-z⁻¹) (F s)) fun s => coverOut (-z⁻¹) (G s) := by
    funext s
    rcases le_or_gt s (1/2) with h2 | h2
    · rw [cat_l F G h2, cat_l _ _ h2]
    · rw [cat_r F G h2, cat_r _ _ h2]
  have e' : coverOut (-z⁻¹) (F 1) = coverOut (-z⁻¹) (G 0) := by rw [e]
  refine ⟨cat_cont h.cont h'.cont e, ?_, ?_, fun s hs => ?_⟩
  · rw [h1]; exact cat_cont h.proj h'.proj e'
  · rw [h1, h.eq, h'.eq]; exact join_fun h.proj h'.proj e'
  · rcases le_or_gt s (1/2) with h2 | h2
    · rw [cat_l F G h2]; exact h.ne _ ⟨by linarith [hs.1], by linarith⟩
    · rw [cat_r F G h2]
      rcases (show 0 ≤ 2*s-1 by linarith).eq_or_lt with h3 | h3
      · linarith
      · exact h'.ne _ ⟨h3, by linarith [hs.2]⟩

theorem cat_one (F G : ℝ → Sph) : cat F G 1 = G 1 := by rw [cat_r F G (by norm_num)]; norm_num

end IGBlueprint.Lib.N64_4Fin
