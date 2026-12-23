import IGBlueprint.Lib.N11_4SdpDefs
import IGBlueprint.Lib.N11_4RdpAgr
import IGBlueprint.Lib.N8_2FarCum

/-!
# Node 11.4, `LaneStep`: the readings

`bank_par`: the times of a curve along the side of a chart. `read_same`: at points which correspond to each other two words with the same
readings along the wall and off it have the same value.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N9_3Fin

local notation "I" => unitInterval

/-- The times of the curve `c` along the side `s` of the chart `f`. -/
structure Par (f : SphereMap) (s : Side) (c : Curve) (θ : ℝ → ℝ) : Prop where
  mono : ∀ a b : ℝ, 0 < a → a < b → θ a < θ b
  mem : ∀ r : ℝ, 0 < r → θ r ∈ Ioo (0 : ℝ) 1
  run : ∀ r : ℝ, 0 < r → c.run (θ r) = f (realPt (s.sign * r))
  onto : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ θ r = t

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign, Side.select]

theorem ray_cont (s : Side) : Continuous fun r : ℝ => realPt (s.sign * r) :=
  N14_1.isEmbedding_realPt.continuous.comp (continuous_const.mul continuous_id)

theorem bank_par {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) {s : Side} {c : Curve} (hc : c.Simple) (hh : halfChord c)
    (bf : bank f s = c.openTrace) : ∃ θ, Par f s c θ := by
  let θ : ℝ → ℝ := fun r => Function.invFunOn c.run I (f (realPt (s.sign * r)))
  have mem : ∀ r : ℝ, 0 < r → ∃ t ∈ Ioo (0 : ℝ) 1, c.run t = f (realPt (s.sign * r)) := fun r hr => by
    have h1 : f (realPt (s.sign * r)) ∈ c.openTrace := bf ▸ ⟨_, ⟨s.sign * r, by show 0 < s.sign * (s.sign * r); rw [← mul_assoc, sign_sq, one_mul]; exact hr, rfl⟩, rfl⟩
    exact h1
  have z0 : f (realPt (s.sign * 0)) = c.run 0 := by
    rw [mul_zero, N7_3Fin.realPt_zero, hf.1.2.1]; exact hh.1.symm
  have tr : ∀ r : ℝ, 0 ≤ r → ∃ t ∈ I, c.run t = f (realPt (s.sign * r)) := fun r hr => by
    rcases hr.eq_or_lt with rfl | hr
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, z0.symm⟩
    · obtain ⟨t, ht, e⟩ := mem r hr
      exact ⟨t, Ioo_subset_Icc_self ht, e⟩
  have sp : ∀ r : ℝ, 0 ≤ r → θ r ∈ I ∧ c.run (θ r) = f (realPt (s.sign * r)) := fun r hr =>
    ⟨Function.invFunOn_mem (tr r hr), Function.invFunOn_eq (tr r hr)⟩
  have cθ : ContinuousOn θ (Ici 0) := by
    refine (N27_3.continuousOn_invRun hc).comp ((hf.1.1.2.comp_continuous (ray_cont s) fun r => N7_3Fin.realPt_mem _).continuousOn) fun r hr => ?_
    obtain ⟨t, ht, e⟩ := tr r hr
    exact ⟨t, ht, e⟩
  have iθ : InjOn θ (Ici 0) := fun a ha b hb h => by
    have h1 : f (realPt (s.sign * a)) = f (realPt (s.sign * b)) := by rw [← (sp a ha).2, ← (sp b hb).2, h]
    have h2 := N14_1.isEmbedding_realPt.injective (hf.2 (N7_3Fin.realPt_mem _) (N7_3Fin.realPt_mem _) h1)
    exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h2
  have t0 : θ 0 = 0 := hc (sp 0 le_rfl).1 ⟨le_rfl, zero_le_one⟩ ((sp 0 le_rfl).2.trans z0)
  refine ⟨θ, fun a b ha hab => ?_, fun r hr => ?_, fun r hr => (sp r hr.le).2, fun t ht => ?_⟩
  · have hb := ha.trans hab
    have m := ContinuousOn.strictMonoOn_of_injOn_Icc hb.le (by rw [t0]; exact (sp b hb.le).1.1) (cθ.mono Icc_subset_Ici_self)
      (iθ.mono Icc_subset_Ici_self)
    exact m ⟨ha.le, hab.le⟩ ⟨hb.le, le_rfl⟩ hab
  · obtain ⟨t, ht, e⟩ := mem r hr
    rw [hc (sp r hr.le).1 (Ioo_subset_Icc_self ht) ((sp r hr.le).2.trans e.symm)]
    exact ht
  · have h1 : c.run t ∈ bank f s := bf ▸ mem_image_of_mem _ ht
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h1
    have hx : 0 < s.sign * x := hx
    refine ⟨s.sign * x, hx, hc (sp _ hx.le).1 (Ioo_subset_Icc_self ht) ?_⟩
    rw [(sp _ hx.le).2, ← mul_assoc, sign_sq, one_mul, e]

/-- Corresponding parameters of two charts. -/
structure Cor (Z : Set Sph) (f g : SphereMap) (s : Side) (T : ℝ → ℝ → Prop) : Prop where
  right : ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ T a b
  left : ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧ T a b
  lt : ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' → T a b → T a' b' → (a < a' ↔ b < b')
  same : ∀ a b : ℝ, 0 < a → 0 < b → T a b → f (realPt (s.sign * a)) ∈ Z ∨ g (realPt (s.sign * b)) ∈ Z → f (realPt (s.sign * a)) = g (realPt (s.sign * b))

theorem exists_cor {f g : SphereMap} {s : Side} {c d : Curve} {θ χ : ℝ → ℝ} (hf : Par f s c θ) (hg : Par g s d χ) {Z : Set Sph}
    (hm : OrderedMatch Z c d) : ∃ T, Cor Z f g s T := by
  obtain ⟨u, hu⟩ := hm
  have mu : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), (u ⟨t, Ioo_subset_Icc_self ht⟩ : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    have h0 : u (⊥ : I) = ⊥ := u.map_bot
    have h1 : u (⊤ : I) = ⊤ := u.map_top
    have a : (⊥ : I) < ⟨t, Ioo_subset_Icc_self ht⟩ := Subtype.mk_lt_mk.2 ht.1
    have b : (⟨t, Ioo_subset_Icc_self ht⟩ : I) < ⊤ := Subtype.mk_lt_mk.2 ht.2
    have a' := u.strictMono a; have b' := u.strictMono b
    rw [h0] at a'; rw [h1] at b'
    exact ⟨a', b'⟩
  have thlt : ∀ {f : SphereMap} {c : Curve} {θ : ℝ → ℝ}, Par f s c θ → ∀ a b : ℝ, 0 < a → 0 < b → (a < b ↔ θ a < θ b) := fun h a b ha hb =>
    ⟨fun k => h.mono a b ha k, fun k => by
      rcases lt_trichotomy a b with h1 | h1 | h1
      · exact h1
      · rw [h1] at k; exact absurd k (lt_irrefl _)
      · exact absurd k (not_lt.2 (h.mono b a hb h1).le)⟩
  refine ⟨fun a b => ∃ h : θ a ∈ I, (u ⟨θ a, h⟩ : ℝ) = χ b, fun a ha => ?_, fun b hb => ?_, ?_, ?_⟩
  · obtain ⟨b, hb, e⟩ := hg.onto _ (mu _ (hf.mem a ha))
    exact ⟨b, hb, Ioo_subset_Icc_self (hf.mem a ha), e.symm⟩
  · set t : I := u.symm ⟨χ b, Ioo_subset_Icc_self (hg.mem b hb)⟩ with ht
    have ut : u t = ⟨χ b, Ioo_subset_Icc_self (hg.mem b hb)⟩ := u.apply_symm_apply _
    have tm : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne t.2.1 fun h => ?_, lt_of_le_of_ne t.2.2 fun h => ?_⟩
      · have : t = ⊥ := Subtype.ext h.symm
        rw [this, u.map_bot] at ut
        exact (hg.mem b hb).1.ne (congrArg Subtype.val ut)
      · have : t = ⊤ := Subtype.ext h
        rw [this, u.map_top] at ut
        exact (hg.mem b hb).2.ne' (congrArg Subtype.val ut)
    obtain ⟨a, ha, e⟩ := hf.onto t tm
    refine ⟨a, ha, Ioo_subset_Icc_self (hf.mem a ha), ?_⟩
    have : (⟨θ a, Ioo_subset_Icc_self (hf.mem a ha)⟩ : I) = t := Subtype.ext e
    rw [this, ut]
  · rintro a b a' b' ha hb ha' hb' ⟨h1, e1⟩ ⟨h2, e2⟩
    rw [thlt hf a a' ha ha', thlt hg b b' hb hb', ← e1, ← e2]
    exact (u.lt_iff_lt (x := ⟨θ a, h1⟩) (y := ⟨θ a', h2⟩)).symm
  · rintro a b ha hb ⟨h1, e1⟩ h
    have h2 := hu ⟨θ a, h1⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, e1, hf.run a ha, hg.run b hb] at h2
    exact h2 h

theorem Cor.symm {Z : Set Sph} {f g : SphereMap} {s : Side} {T : ℝ → ℝ → Prop} (h : Cor Z f g s T) : Cor Z g f s fun b a => T a b :=
  ⟨h.left, h.right, fun b a b' a' hb ha hb' ha' t t' => (h.lt a b a' b' ha hb ha' hb' t t').symm, fun b a hb ha t k => (h.same a b ha hb t k.symm).symm⟩

/-- Just after a point a word is constant. -/
theorem cum_after (W : Word) (s : Side) (r : ℝ) : ∃ r' : ℝ, r < r' ∧ ∀ x : ℝ, r ≤ x → x < r' → W.cum s x = W.cum s r := by
  let S : Finset ℝ := (W.atSide s).toFinset.image fun m => |m.1|
  have h1 : ∀ᶠ x in 𝓝[>] r, ∀ a ∈ S, r < a → x < a := (Finset.eventually_all S).2 fun a _ => by
    by_cases ha : r < a
    · exact (mem_of_superset (Ioo_mem_nhdsGT ha) fun x hx _ => hx.2)
    · exact .of_forall fun x h => absurd h ha
  obtain ⟨r', hr', h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
  refine ⟨r', hr', fun x hx hxr => ?_⟩
  rcases hx.eq_or_lt with rfl | hx'
  · rfl
  have h3 := h2 ⟨hx', hxr⟩
  unfold Word.cum
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : |((W.atSide s).get i).1| ∈ S := Finset.mem_image.2 ⟨_, List.mem_toFinset.2 (List.get_mem _ _), rfl⟩
  by_cases h4 : |((W.atSide s).get i).1| ≤ r
  · rw [ite_eq_left h4, ite_eq_left (h4.trans hx)]
  · rw [ite_eq_right h4, ite_eq_right (not_le.2 (h3 _ hi (not_le.1 h4)))]

/-- **Words with the same readings have the same value at corresponding points.** -/
theorem read_same {Z : Set Sph} (hZ : IsOpen Z) {f g : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole) {s : Side} {T : ℝ → ℝ → Prop}
    (C : Cor Z f g s T) {W W' : Word} {σ : Side} {b c : Side → ℝ} (R : ReadsD Z σ b c W f) (R' : ReadsD Z σ b c W' g) {r q : ℝ} (hr : 0 < r)
    (hq : 0 < q) (h : T r q) (hz : f (realPt (s.sign * r)) ∈ Z) : W.cum s r = W'.cum s q := by
  have habs : ∀ x : ℝ, 0 < x → |s.sign * x| = x := fun x hx => by
    rw [abs_mul, abs_of_pos hx, show |s.sign| = 1 by cases s <;> norm_num [Side.sign, Side.select], one_mul]
  have hside : ∀ x : ℝ, 0 < x → s.sign * x ∈ s.ray := fun x hx => by
    show 0 < s.sign * (s.sign * x); rw [← mul_assoc, sign_sq, one_mul]; exact hx
  obtain ⟨r₁, hr₁, cr⟩ := cum_after W s r
  obtain ⟨q₁, hq₁, cq⟩ := cum_after W' s q
  have cf : Continuous fun x : ℝ => f (realPt (s.sign * x)) := hf.1.1.2.comp_continuous (ray_cont s) fun x => N7_3Fin.realPt_mem _
  obtain ⟨r₂, hr₂, zr⟩ : ∃ r₂ : ℝ, r < r₂ ∧ ∀ x : ℝ, r < x → x < r₂ → f (realPt (s.sign * x)) ∈ Z := by
    obtain ⟨u, hu, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (mem_nhdsWithin_of_mem_nhds (cf.continuousAt.preimage_mem_nhds (hZ.mem_nhds hz)) : _ ∈ 𝓝[>] r)
    exact ⟨u, hu, fun x h2 h3 => h1 ⟨h2, h3⟩⟩
  obtain ⟨r₃, h30, t3⟩ := C.left q₁ (hq.trans hq₁)
  have hr₃ : r < r₃ := (C.lt r q r₃ q₁ hr hq h30 (hq.trans hq₁) h t3).2 hq₁
  set ρ := min r₁ (min r₂ r₃) with hρ
  have rρ : r < ρ := lt_min hr₁ (lt_min hr₂ hr₃)
  -- the partner of a point just after `r`
  have part : ∀ x : ℝ, r < x → x < ρ → ∃ y : ℝ, T x y ∧ q < y ∧ y < q₁ ∧ f (realPt (s.sign * x)) = g (realPt (s.sign * y)) := by
    intro x h1 h2
    obtain ⟨y, hy, t⟩ := C.right x (hr.trans h1)
    exact ⟨y, t, (C.lt _ _ _ _ hr hq (hr.trans h1) hy h t).1 h1,
      (C.lt _ _ _ _ (hr.trans h1) hy h30 (hq.trans hq₁) t t3).1 (h2.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
      C.same x y (hr.trans h1) hy t (Or.inl (zr x h1 (h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))))⟩
  have valr : ∀ x : ℝ, r < x → x < ρ → W.cum s x = W.cum s r := fun x h1 h2 => cr x h1.le (h2.trans_le (min_le_left _ _))
  have zz : ∀ x : ℝ, r < x → x < ρ → f (realPt (s.sign * x)) ∈ Z := fun x h1 h2 => zr x h1 (h2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  by_cases hall : ∀ x : ℝ, r < x → x < ρ → f (realPt (s.sign * x)) ∈ closure σ.physicalRay
  · obtain ⟨x, h1, h2⟩ := exists_between rρ
    obtain ⟨x', h3, h4⟩ := exists_between h2
    obtain ⟨y, ty, y1, y2, ey⟩ := part x h1 h2
    obtain ⟨y', ty', y1', y2', ey'⟩ := part x' (h1.trans h3) h4
    have yy : y < y' := (C.lt _ _ _ _ (hr.trans h1) (hq.trans y1) (hr.trans (h1.trans h3)) (hq.trans y1') ty ty').1 h3
    have nb : ∀ a l m : ℝ, l < a → a < m → ∀ᶠ v : ℝ in 𝓝 (s.sign * a), l < s.sign * v ∧ s.sign * v < m := fun a l m h5 h6 => by
      have hc : ContinuousAt (fun v : ℝ => s.sign * v) (s.sign * a) := (continuous_const.mul continuous_id).continuousAt
      have e : s.sign * (s.sign * a) = a := by rw [← mul_assoc, sign_sq, one_mul]
      exact hc.preimage_mem_nhds (by rw [e]; exact Ioo_mem_nhds h5 h6)
    have ev : ∀ v : ℝ, s.sign * (s.sign * v) = v := fun v => by rw [← mul_assoc, sign_sq, one_mul]
    have w1 := R.wall s (s.sign * x) (hside x (hr.trans h1)) (zz x h1 h2) ((nb x r ρ h1 h2).mono fun v hv => by
      have := hall _ hv.1 hv.2; rwa [ev] at this)
    have w2 := R'.wall s (s.sign * y) (hside y (hq.trans y1)) (ey ▸ zz x h1 h2) ((nb y q y' y1 yy).mono fun v hv => by
      obtain ⟨a, ha, ta⟩ := C.left (s.sign * v) (hq.trans hv.1)
      have a1 : r < a := (C.lt _ _ _ _ hr hq ha (hq.trans hv.1) h ta).2 hv.1
      have a2 : a < ρ := ((C.lt _ _ _ _ ha (hq.trans hv.1) (hr.trans (h1.trans h3)) (hq.trans y1') ta ty').2 hv.2).trans h4
      have := hall a a1 a2
      rw [C.same a _ ha (hq.trans hv.1) ta (Or.inl (zz a a1 a2)), ev] at this
      exact this)
    rw [habs _ (hr.trans h1)] at w1
    rw [habs _ (hq.trans y1)] at w2
    rw [← valr x h1 h2, w1, ← w2, cq y y1.le y2]
  · push Not at hall
    obtain ⟨x, h1, h2, h3⟩ := hall
    obtain ⟨y, ty, y1, y2, ey⟩ := part x h1 h2
    have w1 := R.off s (s.sign * x) (hside x (hr.trans h1)) (zz x h1 h2) h3
    have w2 := R'.off s (s.sign * y) (hside y (hq.trans y1)) (ey ▸ zz x h1 h2) (ey ▸ h3)
    rw [habs _ (hr.trans h1)] at w1
    rw [habs _ (hq.trans y1)] at w2
    rw [← valr x h1 h2, w1, ← w2, cq y y1.le y2]

end IGBlueprint.Lib.N11_4Sdp
