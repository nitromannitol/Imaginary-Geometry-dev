import IGBlueprint.Lib.N53_1FinFloFol
import IGBlueprint.Lib.N63_1FinClk

/-!
# Node 53.1: two initial pieces of rays which run together

`run_ridge`: an initial piece of the curve of a plane ray is read from the ray by a change of time. `pers_of`: if two such pieces run together for a while and
the rays satisfy the merging rule, the pieces go on together. Everything here is deterministic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc)
open IGBlueprint.Lib.N28_4Fin (Ridge pathX crv CR Mat mat_of_rule)
open IGBlueprint.Lib.N63_1Fin (Mvs mvs_ray clk_inv)

local notation "I" => unitInterval

/-- **An initial piece of a ray is read from the ray.** -/
theorem run_ridge {c : Curve} {y : ℝ → ℂ} {z : ℂ} (hy : Ridge y z) (h : c.Prefix (crv y z)) : (∀ r ∈ I, c.run r = pt z) ∨
    ∃ u : ℝ → ℝ, ContinuousOn u (Ioo 0 1) ∧ StrictMonoOn u (Ioo 0 1) ∧ ∀ r ∈ Ioo (0 : ℝ) 1, c.run r = pt (y (u r)) := by
  obtain ⟨t, ht, rfl⟩ := h
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ⟩ := clocked_fun (q := pathX y z) hy.cont_path.continuousOn
  obtain ⟨ψ, ψc, ψm, ψI, ψr', -⟩ := clk_inv hφ (mvs_ray hy)
  have ψr : ∀ r ∈ I, (crv y z).run r = pathX y z (ψ r) := ψr'
  have hm : ∀ {s}, s ∈ I → t * s ∈ I := fun hs => ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
  have eq : ∀ s, (crv y z).run (0 + (t - 0) * s) = (crv y z).run (t * s) := fun s => by rw [sub_zero, zero_add]
  have ce : (crv y z).part 0 t = Curve.ofFun fun s => (crv y z).run (t * s) := N1_2.ofFun_congr fun s _ => eq s
  rw [ce]
  have hqc : ContinuousOn (fun s => (crv y z).run (t * s)) I := ((N17_2Window.continuous_run _).comp (by fun_prop)).continuousOn
  obtain ⟨φ', hφ'⟩ := clocked_fun hqc
  rcases ht.1.eq_or_lt with h0 | h0
  · refine Or.inl fun r hr => ?_
    obtain ⟨s, hs, rfl⟩ := hφ'.surj hr
    rw [hφ'.run s hs, ← h0, zero_mul]
    obtain ⟨s', hs', e⟩ := hφ.surj z0
    have h2 : φ 0 = 0 := le_antisymm (e ▸ hφ.mono z0 hs' hs'.1) (hφ.maps z0).1
    have h3 := hφ.run 0 z0
    rw [h2, N28_4Fin.pathX_zero] at h3
    exact h3
  · refine Or.inr ?_
    have hq : Mvs fun s => (crv y z).run (t * s) := by
      intro a ha b hb hab
      have hab' : t * a < t * b := mul_lt_mul_of_pos_left hab h0
      obtain ⟨x, hx, hne⟩ := mvs_ray hy (ψ (t * a)) (ψI (hm ha)) (ψ (t * b)) (ψI (hm hb)) (ψm (hm ha) (hm hb) hab')
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hab'.le (ψc.mono (Icc_subset_Icc (hm ha).1 (hm hb).2)) hx
      have e1 : t * (s / t) = s := mul_div_cancel₀ s h0.ne'
      refine ⟨s / t, ⟨(le_div_iff₀ h0).2 (by linarith [hs.1]), (div_le_iff₀ h0).2 (by linarith [hs.2])⟩, ?_⟩
      show (crv y z).run (t * (s / t)) ≠ (crv y z).run (t * a)
      rw [e1, ψr s ⟨(hm ha).1.trans hs.1, hs.2.trans (hm hb).2⟩, ψr _ (hm ha)]
      exact hne
    obtain ⟨χ, χc, χm, χI, χr, -⟩ := clk_inv hφ' hq
    set v : ℝ → ℝ := fun r => ψ (t * χ r) with hv
    have vc : ContinuousOn v I := ψc.comp (continuousOn_const.mul χc) fun r hr => hm (χI hr)
    have vm : StrictMonoOn v I := fun a ha b hb hab => ψm (hm (χI ha)) (hm (χI hb)) (mul_lt_mul_of_pos_left (χm ha hb hab) h0)
    have vI : ∀ {r}, r ∈ Ioo (0 : ℝ) 1 → v r ∈ Ioo (0 : ℝ) 1 := fun {r} hr =>
      ⟨(ψI (hm (χI z0))).1.trans_lt (vm z0 ⟨hr.1.le, hr.2.le⟩ hr.1), (vm ⟨hr.1.le, hr.2.le⟩ z1 hr.2).trans_le (ψI (hm (χI z1))).2⟩
    refine ⟨fun r => Real.log (v r / (1 - v r)), ?_, fun a ha b hb hab => ?_, fun r hr => ?_⟩
    · refine ContinuousOn.log ((vc.mono Ioo_subset_Icc_self).div (continuousOn_const.sub (vc.mono Ioo_subset_Icc_self)) fun r hr => ?_) fun r hr => ?_
      · have := (vI hr).2; intro h; linarith
      · exact (div_pos (vI hr).1 (by linarith [(vI hr).2])).ne'
    · have h1 := vm (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) hab
      have h2 := vI ha; have h3 := vI hb
      refine Real.log_lt_log (div_pos h2.1 (by linarith [h2.2])) ?_
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h3.2])]
      nlinarith
    · have hr' := Ioo_subset_Icc_self hr
      rw [χr r hr', ψr _ (hm (χI hr'))]
      show pathX y z (v r) = _
      unfold pathX
      rw [ite_eq_right (not_le.2 (vI hr).1), ite_eq_left (vI hr).2]

/-- Two curves which run together for a while go on together. -/
def Prsi (c c' : Curve) : Prop :=
  ∀ (a m : ℝ) (σ : ℝ → ℝ), 0 < a → a < m → m < 1 → ContinuousOn σ (Icc a m) → StrictMonoOn σ (Icc a m) →
    (∀ r ∈ Icc a m, σ r ∈ Ioo (0 : ℝ) 1 ∧ c'.run (σ r) = c.run r) →
      ∃ m' ∈ Ioo m 1, ∃ τ : ℝ → ℝ, τ m = σ m ∧ ContinuousOn τ (Icc m m') ∧ StrictMonoOn τ (Icc m m') ∧
        ∀ r ∈ Icc m m', τ r ∈ Ioo (0 : ℝ) 1 ∧ c'.run (τ r) = c.run r

/-- A ray rests on no interval. -/
theorem no_rest {y : ℝ → ℂ} {z : ℂ} {p : Sph} (hy : Ridge y z) {a b : ℝ} (hab : a < b) {u : ℝ → ℝ} (cu : ContinuousOn u (Icc a b))
    (mu : StrictMonoOn u (Icc a b)) (h : ∀ r ∈ Icc a b, pt (y (u r)) = p) : False := by
  obtain ⟨d, hd, -, hi⟩ := hy.arc (u a)
  have h1 : ∀ᶠ r in 𝓝[>] a, u r < u a + d ∧ r ∈ Ioc a b := by
    refine Filter.Eventually.and ?_ (Ioc_mem_nhdsGT hab)
    refine ((cu a ⟨le_rfl, hab.le⟩).eventually_lt_const (show u a < u a + d by linarith)).filter_mono ?_
    rw [← nhdsWithin_Ioo_eq_nhdsGT hab]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
  obtain ⟨r, h2, h3⟩ := h1.exists
  have h4 := mu ⟨le_rfl, hab.le⟩ ⟨h3.1.le, h3.2⟩ h3.1
  have h5 : y (u r) = y (u a) := OnePoint.coe_injective ((h r ⟨h3.1.le, h3.2⟩).trans (h a ⟨le_rfl, hab.le⟩).symm)
  exact h4.ne' (hi ⟨by linarith, h2.le⟩ ⟨by linarith, by linarith⟩ h5)

/-- **Two initial pieces of rays which run together go on together.** -/
theorem pers_of {c c' : Curve} {y y' : ℝ → ℂ} {z z' : ℂ} (hy : Ridge y z) (hy' : Ridge y' z') (hr : ∀ a b, y a = y' b → CR y y' a b)
    (hc : c.Prefix (crv y z)) (hc' : c'.Prefix (crv y' z')) : Prsi c c' := by
  intro a m σ ha ham hm cσ mσ e
  have II : ∀ {r}, r ∈ Icc a m → r ∈ Ioo (0 : ℝ) 1 := fun hr => ⟨ha.trans_le hr.1, hr.2.trans_lt hm⟩
  have ma : a ∈ Icc a m := ⟨le_rfl, ham.le⟩
  have mm : m ∈ Icc a m := ⟨ham.le, le_rfl⟩
  rcases run_ridge hy hc with h1 | ⟨u, cu, mu, hu⟩ <;> rcases run_ridge hy' hc' with h2 | ⟨u', cu', mu', hu'⟩
  · -- both rest
    have h3 := (e m mm).1
    have h4 : (0 : ℝ) < min (1 - m) (1 - σ m) := lt_min (by linarith) (by linarith [h3.2])
    refine ⟨m + min (1 - m) (1 - σ m) / 2, ⟨by linarith, by linarith [min_le_left (1 - m) (1 - σ m)]⟩, fun r => σ m + (r - m), by ring,
      by fun_prop, fun x _ x' _ hx => by show σ m + (x - m) < σ m + (x' - m); linarith, fun r hr => ?_⟩
    have h5 : σ m + (r - m) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1, h3.1], by linarith [hr.2, min_le_right (1 - m) (1 - σ m)]⟩
    refine ⟨h5, ?_⟩
    have h6 := (e m mm).2
    rw [h1 m ⟨(ha.trans ham).le, hm.le⟩, h2 _ (Ioo_subset_Icc_self h3)] at h6
    rw [h2 _ (Ioo_subset_Icc_self h5), h1 r ⟨by linarith [hr.1], by linarith [hr.2, min_le_left (1 - m) (1 - σ m)]⟩, h6]
  · exact (no_rest hy' (p := pt z) ham (cu'.comp cσ fun r hr => (e r hr).1) (mu'.comp mσ fun r hr => (e r hr).1) fun r hr => by
      show pt (y' (u' (σ r))) = _
      rw [← hu' _ (e r hr).1, (e r hr).2, h1 r (Ioo_subset_Icc_self (II hr))]).elim
  · exact (no_rest hy (p := pt z') ham (cu.mono fun r hr => II hr) (mu.mono fun r hr => II hr) fun r hr => by
      rw [← hu _ (II hr), ← (e r hr).2, h2 _ (Ioo_subset_Icc_self (e r hr).1)]).elim
  · -- a short stretch before `m` on which `y` is injective
    obtain ⟨d, hd, -, hi⟩ := hy.arc (u m)
    have cum : ContinuousOn u (Icc a m) := cu.mono fun r hr => II hr
    obtain ⟨t₁, h1, h1'⟩ : ∃ t₁, u m - d < u t₁ ∧ t₁ ∈ Ioo a m := by
      have h2 : ∀ᶠ r in 𝓝[<] m, u m - d < u r := by
        refine ((cum m mm).eventually_const_lt (show u m - d < u m by linarith)).filter_mono ?_
        rw [← nhdsWithin_Ioo_eq_nhdsLT ham]; exact nhdsWithin_mono _ Ioo_subset_Icc_self
      exact (h2.and (Ioo_mem_nhdsLT ham)).exists
    have s1 : Icc t₁ m ⊆ Icc a m := Icc_subset_Icc_left h1'.1.le
    have inj : InjOn (y ∘ u) (Icc t₁ m) := hi.comp (mu.injOn.mono fun r hr => II (s1 hr)) fun r hr =>
      ⟨h1.le.trans (mu.monotoneOn (II (s1 ⟨le_rfl, h1'.2.le⟩)) (II (s1 hr)) hr.1),
        (mu.monotoneOn (II (s1 hr)) (II mm) hr.2).trans (by linarith)⟩
    have F1 : Fol (y ∘ u) y' t₁ m (u' ∘ σ) := ⟨(cu'.comp (cσ.mono s1) fun r hr => (e r (s1 hr)).1), mu'.comp (mσ.mono s1) fun r hr => (e r (s1 hr)).1,
      fun r hr => OnePoint.coe_injective (by
        show pt (y' (u' (σ r))) = pt (y (u r))
        rw [← hu' _ (e r (s1 hr)).1, ← hu _ (II (s1 hr))]; exact (e r (s1 hr)).2)⟩
    -- the rays are joined
    have hut : u t₁ < u m := mu (II (s1 ⟨le_rfl, h1'.2.le⟩)) (II mm) h1'.2
    obtain ⟨R, cR, mR, hR, hl⟩ := inv_clk h1'.2.le (cum.mono s1) (mu.mono fun r hr => II (s1 hr))
    have co : Co y y' (u t₁) (u' (σ t₁)) := ⟨u m, hut, u' ∘ σ ∘ R, by show u' (σ (R (u t₁))) = _; rw [hl t₁ ⟨le_rfl, h1'.2.le⟩],
      F1.cont.comp cR fun r hr => (hR r hr).1, F1.mono.comp mR fun r hr => (hR r hr).1, fun r hr => by
        show y' (u' (σ (R r))) = y r
        have h2 := F1.pos (R r) (hR r hr).1
        rw [show y' (u' (σ (R r))) = y (u (R r)) from h2, (hR r hr).2]⟩
    obtain ⟨E, hE⟩ := mat_of_rule hy hy' hr co
    set g : ℝ → ℝ := fun x => if hx : u t₁ ≤ x then (E ⟨x, hx⟩ : ℝ) else 0 with hg
    have eg : ∀ x (hx : u t₁ ≤ x), g x = E ⟨x, hx⟩ := fun x hx => dite_eq_left hx
    have cg : ContinuousOn g (Ici (u t₁)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp E.continuous).congr fun x => (eg x x.2).symm
    have mg : StrictMonoOn g (Ici (u t₁)) := fun x hx x' hx' hlt => by rw [eg x hx, eg x' hx']; exact E.strictMono hlt
    have gy : ∀ x (hx : u t₁ ≤ x), y' (g x) = y x := fun x hx => by rw [eg x hx]; exact hE ⟨x, hx⟩
    have hub : ∀ {r}, r ∈ Ico t₁ 1 → u r ∈ Ici (u t₁) := fun hr =>
      mu.monotoneOn (II (s1 ⟨le_rfl, h1'.2.le⟩)) ⟨(II (s1 ⟨le_rfl, h1'.2.le⟩)).1.trans_le hr.1, hr.2⟩ hr.1
    have h01 : ∀ {r}, r ∈ Ico t₁ 1 → r ∈ Ioo (0 : ℝ) 1 := fun hr => ⟨(II (s1 ⟨le_rfl, h1'.2.le⟩)).1.trans_le hr.1, hr.2⟩
    have s2 : Icc t₁ m ⊆ Ico t₁ 1 := fun r hr => ⟨hr.1, hr.2.trans_lt hm⟩
    have F2 : Fol (y ∘ u) y' t₁ m (g ∘ u) := ⟨cg.comp (cum.mono s1) fun r hr => hub (s2 hr), mg.comp (mu.mono fun r hr => II (s1 hr)) fun r hr => hub (s2 hr),
      fun r hr => gy _ (hub (s2 hr))⟩
    have e1 : u' (σ m) = g (u m) := fol_same F1 F2 inj (by
      show u' (σ t₁) = g (u t₁)
      rw [eg _ le_rfl]
      exact (congrArg Subtype.val E.map_bot).symm) ⟨h1'.2.le, le_rfl⟩
    -- after `m`
    obtain ⟨m₁, hm₁, hm₁'⟩ := exists_between hm
    have h3 := (e m mm).1
    obtain ⟨b, hb, hb'⟩ := exists_between h3.2
    have s3 : Icc m m₁ ⊆ Ico t₁ 1 := fun r hr => ⟨h1'.2.le.trans hr.1, hr.2.trans_lt hm₁'⟩
    have s4 : Icc (σ m) b ⊆ Ioo 0 1 := fun r hr => ⟨h3.1.trans_le hr.1, hr.2.trans_lt hb'⟩
    obtain ⟨m', hm', κ, k0, k1, k2, k3⟩ := meet_clk (ρ := g ∘ u) (σ := u') hm₁ hb (cg.comp (cu.mono fun r hr => h01 (s3 hr)) fun r hr => hub (s3 hr))
      (mg.comp (mu.mono fun r hr => h01 (s3 hr)) fun r hr => hub (s3 hr)) (cu'.mono s4) (mu'.mono s4) e1.symm
    refine ⟨m', ⟨hm'.1, hm'.2.trans_lt hm₁'⟩, κ, k0, k1, k2, fun r hr => ⟨s4 (k3 r hr).1, ?_⟩⟩
    have hr' := s3 ⟨hr.1, hr.2.trans hm'.2⟩
    rw [hu' _ (s4 (k3 r hr).1), (k3 r hr).2, hu _ (h01 hr')]
    exact congrArg pt (gy _ (hub hr'))

end IGBlueprint.Lib.N53_1Fin
