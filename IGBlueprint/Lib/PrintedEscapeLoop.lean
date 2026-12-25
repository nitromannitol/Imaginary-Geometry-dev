import IGBlueprint.Lib.N29_12FinExt
import IGBlueprint.Lib.N29_12FinPath

/-!
# A line with two arcs on top of each other runs round a loop

`loop_of_shared`: let `z` be a followed line of the logarithms without limit in the domain. If the
points of one arc of `z` lie on another arc of `z` at disjoint times, then from some time on `z` is
a periodic followed path `c` run once after the other, and two times of `c` from which it runs on in
the same way differ by a multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {U : Window} {h : Fld U}

/-- Following survives an increasing change of time. -/
theorem fl_time {u : ℝ → ℂ} {c : ℝ → ℝ} {t : ℝ} (hc : Continuous c) (hm : StrictMono c)
    (H : Fl hk hG F φ w p h u (c t)) : Fl hk hG F φ w p h (fun r => u (c r)) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, hs, hpast, ε, hε, σ, hσ0, hσ⟩ := H
  have hev : ∀ᶠ r in 𝓝 t, c r ∈ Ioo (c t - ε) (c t + ε) :=
    hc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmaps : MapsTo c (Icc (t - δ / 2) (t + δ / 2)) (Icc (c t - ε) (c t + ε)) := by
    intro r hr
    have h1 : dist r t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    exact Ioo_subset_Icc_self (hball h1)
  refine ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, hs, hpast, δ / 2, by linarith, fun r => σ (c r),
    hσ0, hσ.cont.comp hc.continuousOn hmaps, hσ.mono.comp (hm.strictMonoOn _) hmaps,
    fun r hr => hσ.pos (c r) (hmaps hr)⟩

/-- A followed continuous path is simple near every time. -/
theorem fl_local {z : ℝ → ℂ} {t : ℝ} (hz : Continuous z) (H : Fl hk hG F φ w p h z t) :
    LocArc z t :=
  locArc_log (Eventually.of_forall fun _ => hz.continuousAt) H.locArc

theorem locArc_near {z : ℝ → ℂ} {t : ℝ} (H : LocArc z t) :
    ∃ d > 0, InjOn z (Icc (t - d) (t + d)) := by
  obtain ⟨d, hd, -, hi⟩ := H
  exact ⟨d, hd, hi⟩

/-- An inverse on a compact set of injectivity is continuous. -/
theorem contOn_of_inj {z β : ℝ → ℂ} {f : ℝ → ℝ} {J A : Set ℝ} (hJ : IsCompact J)
    (hz : Continuous z) (hβ : Continuous β) (hi : InjOn z J) (hf : ∀ r ∈ A, f r ∈ J)
    (he : ∀ r ∈ A, z (f r) = β r) : ContinuousOn f A := by
  refine continuousOn_iff_isClosed.2 fun C hC =>
    ⟨β ⁻¹' (z '' (C ∩ J)), (((hJ.inter_left hC).image hz).isClosed).preimage hβ, ?_⟩
  ext r
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨f r, ⟨h1, hf r h2⟩, he r h2⟩, h2⟩
  · rintro ⟨⟨t, ht, et⟩, h2⟩
    have : t = f r := hi ht.2 (hf r h2) (et.trans (he r h2).symm)
    exact ⟨show f r ∈ C from this ▸ ht.1, h2⟩

/-- Finitely many closed sets which cover an interval: one of them contains an interval. -/
theorem interval_of_cover {ι : Type*} (I : Finset ι) (A : ι → Set ℝ) (hA : ∀ i ∈ I, IsClosed (A i))
    {a b : ℝ} (hab : a < b) (hcov : Ioo a b ⊆ ⋃ i ∈ I, A i) :
    ∃ i ∈ I, ∃ a' b', a' < b' ∧ Ioo a' b' ⊆ A i ∧ Ioo a' b' ⊆ Ioo a b := by
  classical
  induction I using Finset.induction_on generalizing a b with
  | empty =>
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hab
    simpa using hcov hx
  | insert i I hi ih =>
    by_cases h1 : Ioo a b ⊆ A i
    · exact ⟨i, Finset.mem_insert_self _ _, a, b, hab, h1, Subset.rfl⟩
    obtain ⟨x, hx, hxA⟩ := not_subset.1 h1
    have ho : IsOpen (Ioo a b \ A i) := isOpen_Ioo.sdiff (hA i (Finset.mem_insert_self _ _))
    obtain ⟨l, u, hxlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds ⟨hx, hxA⟩)
    obtain ⟨j, hj, a', b', hab', h2, h3⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (hxlu.1.trans hxlu.2) fun y hy => by
        have hy' := hsub hy
        have := hcov hy'.1
        rw [Finset.set_biUnion_insert] at this
        exact this.resolve_left hy'.2
    exact ⟨j, Finset.mem_insert_of_mem hj, a', b', hab', h2,
      h3.trans (hsub.trans sdiff_subset)⟩

/-- **Two arcs on top of each other run the same way**, by the contact rule. -/
theorem co_of_shared {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hdis : b < c ∨ d < a)
    (hsh : z '' Icc a b ⊆ z '' Icc c d) : ∃ u v, 0 < u ∧ u < v ∧ Co z z u v := by
  have loc : ∀ t > 0, ∃ δ > 0, InjOn z (Icc (t - δ) (t + δ)) := fun t ht =>
    locArc_near (fl_local hz (hfl t ht))
  obtain ⟨δa, hδa, hia⟩ := loc a ha
  set b1 := min b (a + δa) with hb1
  have hab1 : a < b1 := lt_min hab (by linarith)
  have hinj1 : InjOn z (Icc a b1) :=
    hia.mono (Icc_subset_Icc (by linarith) (min_le_right _ _))
  -- cover the second arc by finitely many arcs of injectivity
  have : ∀ x ∈ Icc c d, ∃ δ > 0, InjOn z (Icc (x - δ) (x + δ)) := fun x hx =>
    loc x (hc.trans_le hx.1)
  choose! δ hδ hinj using this
  obtain ⟨I, hI, hcov⟩ := (isCompact_Icc (a := c) (b := d)).elim_nhds_subcover
    (fun x => Ioo (x - δ x) (x + δ x)) fun x hx =>
      Ioo_mem_nhds (by linarith [hδ x hx]) (by linarith [hδ x hx])
  set J : ℝ → Set ℝ := fun x => Icc (x - δ x) (x + δ x) ∩ Icc c d with hJ
  have hJc : ∀ x, IsCompact (J x) := fun x => isCompact_Icc.inter_right isClosed_Icc
  obtain ⟨x, hx, a', b', hab', hA, hsub⟩ := interval_of_cover I (fun x => z ⁻¹' (z '' J x))
    (fun x _ => ((hJc x).image hz).isClosed.preimage hz) hab1 fun r hr => by
      have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2.le.trans (min_le_left _ _)⟩
      obtain ⟨t, ht, et⟩ := hsh (mem_image_of_mem _ hr')
      have := hcov ht
      simp only [mem_iUnion] at this ⊢
      obtain ⟨x, hx, htx⟩ := this
      exact ⟨x, hx, t, ⟨Ioo_subset_Icc_self htx, ht⟩, et⟩
  set a2 := a' + (b' - a') / 3 with ha2
  set b2 := a' + 2 * (b' - a') / 3 with hb2
  have h22 : a2 < b2 := by rw [ha2, hb2]; linarith
  have hin : Icc a2 b2 ⊆ Ioo a' b' := Icc_subset_Ioo (by rw [ha2]; linarith) (by rw [hb2]; linarith)
  have key : ∀ r ∈ Icc a2 b2, ∃ t ∈ J x, z t = z r := fun r hr => hA (hin hr)
  choose! f hfJ hfz using key
  have hIab : Icc a2 b2 ⊆ Icc a b1 := fun r hr => Ioo_subset_Icc_self (hsub (hin hr))
  have hfc : ContinuousOn f (Icc a2 b2) :=
    contOn_of_inj (hJc x) hz hz ((hinj x (hI x hx)).mono inter_subset_left) hfJ hfz
  have hfi : InjOn f (Icc a2 b2) := fun r hr s hs hrs =>
    hinj1 (hIab hr) (hIab hs) (by rw [← hfz r hr, ← hfz s hs, hrs])
  -- the times of the two arcs are apart
  have hpos : ∀ r ∈ Icc a2 b2, 0 < r ∧ 0 < f r ∧ r ≠ f r := by
    intro r hr
    have h1 := hIab hr
    have h2 := (hfJ r hr).2
    refine ⟨ha.trans_le h1.1, hc.trans_le h2.1, fun e => ?_⟩
    have h3 : r ≤ b := h1.2.trans (min_le_left _ _)
    rcases hdis with hd | hd
    · linarith [h2.1]
    · linarith [h2.2, h1.1]
  have hm2 : a2 ∈ Icc a2 b2 := left_mem_Icc.2 h22.le
  rcases hfc.strictMonoOn_of_injOn_Icc' h22.le hfi with hm | hm
  · have hco : Co z z a2 (f a2) := ⟨b2, h22, f, rfl, hfc, hm, hfz⟩
    obtain ⟨h1, h2, h3⟩ := hpos a2 hm2
    rcases lt_or_gt_of_ne h3 with hlt | hlt
    · exact ⟨_, _, h1, hlt, hco⟩
    · exact ⟨_, _, h2, hlt, hco.symm⟩
  · exfalso
    set m := (a2 + b2) / 2 with hm'
    have hmm : m ∈ Icc a2 b2 := ⟨by rw [hm']; linarith, by rw [hm']; linarith⟩
    have hsub' : Icc m b2 ⊆ Icc a2 b2 := Icc_subset_Icc hmm.1 le_rfl
    have hco : Co z (neg z) m (-f m) := by
      refine ⟨b2, by rw [hm']; linarith, fun r => -f r, rfl, (hfc.mono hsub').neg,
        fun r hr s hs hrs => neg_lt_neg (hm (hsub' hr) (hsub' hs) hrs), fun r hr => ?_⟩
      show z (- -f r) = z r
      rw [neg_neg]
      exact hfz r (hsub' hr)
    obtain ⟨h1, h2, -⟩ := hpos m hmm
    exact ((hfl m h1).cr (hfl (f m) h2) (hfz m hmm).symm).norev (Co.exp hco)

/-- **The line runs on for ever in the same way**: from `z u = z v` run on alike, `u < v`, there is
an increasing `f` of the later times with `z ∘ f = z` and `f r > r`. -/
theorem chase {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    (nl : ∀ r > 0, ¬Tendsto (fun r => Complex.exp (z r)) atTop (𝓝 (Complex.exp (z r))))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hco : Co z z u v) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici u) ∧ StrictMonoOn f (Ici u) ∧ f u = v ∧
      ∀ r ≥ u, z (f r) = z r ∧ r < f r := by
  have hv : 0 < v := hu.trans huv
  obtain ⟨u1, hu1, σ, hσu, hσ⟩ := hco
  have huv0 : z u = z v := by rw [← hσu]; exact (hσ.pos u ⟨le_rfl, hu1.le⟩).symm
  set s₀ := u1 - u with hs₀
  have hs0 : 0 < s₀ := by rw [hs₀]; linarith
  set x : ℝ → ℂ := fun r => z (u + r) with hx
  set y : ℝ → ℂ := fun r => z (v + r) with hy
  have hxc : Continuous x := hz.comp (continuous_const.add continuous_id)
  have hyc : Continuous y := hz.comp (continuous_const.add continuous_id)
  have htime : ∀ a : ℝ, Continuous (fun r => a + r) ∧ StrictMono (fun r => a + r) := fun a =>
    ⟨continuous_const.add continuous_id, fun _ _ hab => by dsimp only; linarith⟩
  -- follow to every time
  have ex : ∀ B, s₀ ≤ B → ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ContinuousOn τ (Icc 0 B) ∧
      StrictMonoOn τ (Icc 0 B) ∧ ∀ r ∈ Icc 0 B, z (v + τ r) = z (u + r) := by
    intro B hB
    have hB0 : 0 ≤ B := hs0.le.trans hB
    have hσ' : Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 s₀
        (fun r => σ (u + r) - v) := by
      have hm : MapsTo (fun r => u + r) (Icc 0 s₀) (Icc u u1) := fun r hr =>
        ⟨by dsimp only; linarith [hr.1], by dsimp only; rw [hs₀] at hr; linarith [hr.2]⟩
      refine ⟨(hσ.cont.comp (htime u).1.continuousOn hm).sub continuousOn_const,
        fun a ha b hb hab => ?_, fun r hr => ?_⟩
      · exact sub_lt_sub_right (hσ.mono (hm ha) (hm hb) ((htime u).2 hab)) v
      · show Complex.exp (z (v + (σ (u + r) - v))) = Complex.exp (z (u + r))
        rw [add_sub_cancel, hσ.pos (u + r) (hm hr)]
    obtain ⟨τ, τ0, hτ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (h := h)
      (x := x) (y := y) (B := B) (s₀ := s₀) hxc.continuousOn hyc
      (by simp only [hx, hy, add_zero]; exact huv0)
      (fun t ht => fl_time (htime u).1 (htime u).2 (hfl _ (by linarith [ht.1])))
      (fun t ht => fl_time (htime v).1 (htime v).2 (hfl _ (by linarith)))
      (fun r hr hT => by
        refine nl (u + r) (by linarith [hr.1]) ?_
        have := hT.comp (tendsto_atTop_add_const_right atTop (-v) tendsto_id)
        refine this.congr fun t => ?_
        show Complex.exp (z (v + (t + -v))) = _
        rw [show v + (t + -v) = t by ring])
      hs0 hB (σ₀ := fun r => σ (u + r) - v) (by simp [hσu]) hσ'
    refine ⟨τ, τ0, hτ.cont, hτ.mono, ?_⟩
    have e : EqOn (fun r => z (v + τ r)) x (Icc 0 B) :=
      log_eqOn isPreconnected_Icc
        (hz.comp_continuousOn (continuousOn_const.add hτ.cont)) hxc.continuousOn
        (fun r hr => hτ.pos r hr) (a := 0) ⟨le_rfl, hB0⟩
        (by simp only [hx, τ0, add_zero]; exact huv0.symm)
    exact fun r hr => e hr
  choose! τ τ0 τc τm τz using ex
  -- followings agree
  have nonneg : ∀ B, s₀ ≤ B → ∀ r ∈ Icc 0 B, 0 ≤ τ B r := by
    intro B hB r hr
    have := (τm B hB).monotoneOn ⟨le_rfl, hs0.le.trans hB⟩ hr hr.1
    rwa [τ0 B hB] at this
  have agree : ∀ B C, s₀ ≤ B → B ≤ C → EqOn (τ B) (τ C) (Icc 0 B) := by
    intro B C hB hBC
    have hC := hB.trans hBC
    have hsub : Icc 0 B ⊆ Icc 0 C := Icc_subset_Icc le_rfl hBC
    have hcl : IsClosed ({r | τ B r = τ C r} ∩ Icc 0 B) := by
      have := (isClosed_Icc.isClosed_eq (τc B hB) ((τc C hC).mono hsub))
      rwa [inter_comm]
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin ((τ0 B hB).trans (τ0 C hC).symm) ?_
    rintro r ⟨he, hr⟩
    have hr' : r ∈ Icc 0 B := Ico_subset_Icc_self hr
    have he' : τ B r = τ C r := he
    have hpos : 0 < v + τ B r := by linarith [nonneg B hB r hr']
    obtain ⟨δ, hδ, hi⟩ := locArc_near (fl_local hz (hfl _ hpos))
    have hIco : Icc 0 B ∈ 𝓝[>] r :=
      mem_of_superset (Ioo_mem_nhdsGT hr.2) fun q hq => ⟨hr.1.trans hq.1.le, hq.2.le⟩
    have close : ∀ D, s₀ ≤ D → Icc 0 B ⊆ Icc 0 D → τ D r = τ B r →
        ∀ᶠ q in 𝓝[>] r, v + τ D q ∈ Icc (v + τ B r - δ) (v + τ B r + δ) := by
      intro D hD hs hDr
      have h1 : ContinuousWithinAt (τ D) (Icc 0 B) r := ((τc D hD).mono hs) r hr'
      have h2 : Tendsto (fun q => v + τ D q) (𝓝[>] r) (𝓝 (v + τ B r)) := by
        rw [← hDr]
        exact tendsto_const_nhds.add (h1.tendsto.mono_left (nhdsWithin_le_iff.2 hIco))
      exact h2 (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [close B hB Subset.rfl rfl, close C hC hsub he'.symm, hIco] with q h1 h2 hq
    have := hi h1 h2 (by rw [τz B hB q hq, τz C hC q (hsub hq)])
    exact add_left_cancel this
  set f : ℝ → ℝ := fun r => v + τ (max s₀ (r - u)) (r - u) with hf
  have mem : ∀ r ≥ u, ∀ B, r - u ≤ B → r - u ∈ Icc 0 B := fun r hr B hB => ⟨by linarith, hB⟩
  have feq : ∀ B, s₀ ≤ B → ∀ r ∈ Icc u (u + B), f r = v + τ B (r - u) := by
    intro B hB r hr
    have h1 : r - u ≤ B := by linarith [hr.2]
    have := agree (max s₀ (r - u)) B (le_max_left _ _) (max_le hB h1)
      (mem r hr.1 _ (le_max_right _ _))
    simp only [hf, this]
  have big : ∀ r : ℝ, s₀ ≤ max s₀ (r - u + 1) := fun r => le_max_left _ _
  have inB : ∀ r ≥ u, r ∈ Ico u (u + max s₀ (r - u + 1)) := fun r hr =>
    ⟨hr, by linarith [le_max_right s₀ (r - u + 1)]⟩
  have hfm : ∀ B, s₀ ≤ B → StrictMonoOn f (Icc u (u + B)) := by
    intro B hB a ha b hb hab
    rw [feq B hB a ha, feq B hB b hb]
    have := τm B hB (mem a ha.1 B (by linarith [ha.2])) (mem b hb.1 B (by linarith [hb.2]))
      (sub_lt_sub_right hab u)
    linarith
  have hfc : ∀ B, s₀ ≤ B → ContinuousOn f (Icc u (u + B)) := by
    intro B hB
    refine ContinuousOn.congr ?_ (feq B hB)
    exact continuousOn_const.add ((τc B hB).comp (continuousOn_id.sub continuousOn_const)
      fun r hr => mem r hr.1 B (show r - u ≤ B by linarith [hr.2]))
  have fz : ∀ r ≥ u, z (f r) = z r := by
    intro r hr
    have := τz (max s₀ (r - u)) (le_max_left _ _) (r - u) (mem r hr _ (le_max_right _ _))
    rwa [add_sub_cancel] at this
  have fmono : StrictMonoOn f (Ici u) := by
    intro a ha b hb hab
    have hb' := inB b hb
    exact hfm _ (big b) ⟨ha, hab.le.trans hb'.2.le⟩ (Ico_subset_Icc_self hb') hab
  have fcont : ContinuousOn f (Ici u) := by
    intro r hr
    have h1 := inB r hr
    refine (hfc _ (big r) r (Ico_subset_Icc_self h1)).mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin (Ici u) (Iio_mem_nhds h1.2)) fun q hq =>
      ⟨hq.1, hq.2.le⟩
  have fu : f u = v := by
    have h1 : max s₀ (u - u) = s₀ := by rw [sub_self]; exact max_eq_left hs0.le
    show v + τ (max s₀ (u - u)) (u - u) = v
    rw [h1, sub_self, τ0 s₀ le_rfl, add_zero]
  refine ⟨f, fcont, fmono, fu, fun r hr => ⟨fz r hr, ?_⟩⟩
  -- no time is fixed
  by_contra hle
  set E : Set ℝ := {q | f q ≤ q} ∩ Icc u r with hE
  have hEc : IsClosed E := by
    have := isClosed_Icc.isClosed_le (fcont.mono (show Icc u r ⊆ Ici u from fun _ hq => hq.1))
      continuousOn_id
    rw [hE, inter_comm]
    exact this
  have hEne : E.Nonempty := ⟨r, not_lt.1 hle, hr, le_rfl⟩
  have hEb : BddBelow E := ⟨u, fun q hq => hq.2.1⟩
  set r0 := sInf E with hr0
  have h0 : r0 ∈ E := hEc.csInf_mem hEne hEb
  have hur0 : u < r0 := by
    refine lt_of_le_of_ne h0.2.1 fun e => ?_
    have := h0.1
    rw [mem_setOf_eq, ← e, fu] at this
    linarith
  have hlt : ∀ q, u ≤ q → q < r0 → q < f q := by
    intro q h1 h2
    by_contra h3
    exact absurd (csInf_le hEb ⟨not_lt.1 h3, h1, h2.le.trans h0.2.2⟩) (not_le.2 h2)
  have hfr0 : f r0 = r0 := by
    refine le_antisymm h0.1 ?_
    have : NeBot (𝓝[Ico u r0] r0) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hur0.ne]
      exact right_mem_Icc.2 hur0.le
    refine le_of_tendsto_of_tendsto (b := 𝓝[Ico u r0] r0)
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      ((fcont r0 hur0.le).mono Ico_subset_Ici_self) ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hlt q hq.1 hq.2).le
  obtain ⟨δ, hδ, hi⟩ := locArc_near (fl_local hz (hfl r0 (hu.trans hur0)))
  have hcont : ContinuousAt f r0 := fcont.continuousAt (Ici_mem_nhds hur0)
  have e1 : ∀ᶠ q in 𝓝 r0, f q ∈ Icc (r0 - δ) (r0 + δ) := by
    have := hcont.tendsto
    rw [hfr0] at this
    exact this (Icc_mem_nhds (by linarith) (by linarith))
  have e2 : ∀ᶠ q in 𝓝 r0, q ∈ Icc (r0 - δ) (r0 + δ) ∧ u < q :=
    (show ∀ᶠ q in 𝓝 r0, q ∈ Icc (r0 - δ) (r0 + δ) from
      Icc_mem_nhds (by linarith) (by linarith)).and (Ioi_mem_nhds hur0)
  obtain ⟨l, m, hlm, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (e1.and e2)
  obtain ⟨q, hq1, hq2⟩ := exists_between hlm.1
  have hq := hsub ⟨hq1, hq2.trans hlm.2⟩
  have := hi hq.1 hq.2.1 (fz q hq.2.2.le)
  exact (hlt q hq.2.2.le hq2).ne' this

/-- Two followings of one path which meet have been equal since the start. -/
theorem follow_eq {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    {f g : ℝ → ℝ} {a r : ℝ} (ha : 0 < a) (har : a ≤ r) (hf : ContinuousOn f (Ici a))
    (hg : ContinuousOn g (Ici a)) (hfp : ∀ q ≥ a, z (f q) = z q ∧ q < f q)
    (hgp : ∀ q ≥ a, z (g q) = z q ∧ q < g q) (h : f r = g r) : f a = g a := by
  set E : Set ℝ := {q | f q = g q} ∩ Icc a r with hE
  have hsub : Icc a r ⊆ Ici a := Icc_subset_Ici_self
  have hEc : IsClosed E := by
    have := isClosed_Icc.isClosed_eq (hf.mono hsub) (hg.mono hsub)
    rw [hE, inter_comm]
    exact this
  have hEne : E.Nonempty := ⟨r, h, har, le_rfl⟩
  have hEb : BddBelow E := ⟨a, fun q hq => hq.2.1⟩
  set r0 := sInf E with hr0
  have h0 : r0 ∈ E := hEc.csInf_mem hEne hEb
  rcases h0.2.1.eq_or_lt with e | hlt
  · rw [e]; exact h0.1
  exfalso
  have h01 : f r0 = g r0 := h0.1
  have hpos : 0 < f r0 := (ha.trans hlt).trans (hfp r0 hlt.le).2
  obtain ⟨δ, hδ, hi⟩ := locArc_near (fl_local hz (hfl _ hpos))
  have e1 : ∀ᶠ q in 𝓝 r0, f q ∈ Icc (f r0 - δ) (f r0 + δ) :=
    (hf.continuousAt (Ici_mem_nhds hlt)).tendsto (Icc_mem_nhds (by linarith) (by linarith))
  have e2 : ∀ᶠ q in 𝓝 r0, g q ∈ Icc (f r0 - δ) (f r0 + δ) := by
    have := (hg.continuousAt (Ici_mem_nhds hlt)).tendsto
    rw [← h01] at this
    exact this (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨l, m, hlm, hmem⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 ((e1.and e2).and (Ioi_mem_nhds hlt))
  obtain ⟨q, hq1, hq2⟩ := exists_between (show max l a < r0 from max_lt hlm.1 hlt)
  have hq := hmem ⟨(le_max_left _ _).trans_lt hq1, hq2.trans hlm.2⟩
  have haq : a ≤ q := (le_max_right _ _).trans hq1.le
  have heq : f q = g q := hi hq.1.1 hq.1.2 (by rw [(hfp q haq).1, (hgp q haq).1])
  exact absurd (csInf_le hEb ⟨heq, haq, hq2.le.trans h0.2.2⟩) (not_le.2 hq2)

theorem co_of_follow {z : ℝ → ℂ} {f : ℝ → ℝ} {a r : ℝ} (har : a ≤ r) (hf : ContinuousOn f (Ici a))
    (hm : StrictMonoOn f (Ici a)) (hp : ∀ q ≥ a, z (f q) = z q) : Co z z r (f r) := by
  have hsub : Icc r (r + 1) ⊆ Ici a := fun q hq => har.trans hq.1
  exact ⟨r + 1, by linarith, f, rfl, hf.mono hsub, hm.mono hsub, fun q hq => hp q (hsub hq)⟩

/-- A shift of both times by periods. -/
theorem co_shift {c : ℝ → ℂ} {x y a b : ℝ} (hx : Function.Periodic c x) (hy : Function.Periodic c y)
    (h : Co c c a b) : Co c c (a - x) (b - y) := by
  obtain ⟨u1, hu1, σ, h0, hσ⟩ := h
  have hm : MapsTo (fun r => r + x) (Icc (a - x) (u1 - x)) (Icc a u1) := fun r hr =>
    ⟨by dsimp only; linarith [hr.1], by dsimp only; linarith [hr.2]⟩
  refine ⟨u1 - x, by linarith, fun r => σ (r + x) - y, by simp [h0],
    (hσ.cont.comp (continuous_id.add continuous_const).continuousOn hm).sub continuousOn_const,
    fun r hr q hq hrq => sub_lt_sub_right (hσ.mono (hm hr) (hm hq) (by dsimp only; linarith)) y,
    fun r hr => ?_⟩
  show c (σ (r + x) - y) = c r
  rw [hy.sub_eq, hσ.pos (r + x) (hm hr), hx]

/-- **The line runs round a loop.** -/
theorem loop_of_co {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    (nl : ∀ r > 0, ¬Tendsto (fun r => Complex.exp (z r)) atTop (𝓝 (Complex.exp (z r))))
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hco : Co z z u v) :
    ∃ c : ℝ → ℂ, ∃ τ > 0, ∃ s > 0, ∃ ψ : ℝ → ℝ, Continuous c ∧ Function.Periodic c τ ∧
      Continuous ψ ∧ StrictMono ψ ∧ (∀ r, s ≤ r → c r = z (ψ r)) ∧
      (∀ r, Fl hk hG F φ w p h c r) ∧ (∀ a b, Co c c a b → ∃ n : ℤ, b - a = n * τ) := by
  -- the first return
  have hfin : {t | t ∈ Icc u v ∧ z t = z u}.Finite := by
    have : ∀ x ∈ Icc u v, ∃ δ > 0, InjOn z (Icc (x - δ) (x + δ)) := fun x hx =>
      locArc_near (fl_local hz (hfl x (hu.trans_le hx.1)))
    choose! δ hδ hinj using this
    obtain ⟨I, hI, hcov⟩ := (isCompact_Icc (a := u) (b := v)).elim_nhds_subcover
      (fun x => Ioo (x - δ x) (x + δ x)) fun x hx =>
        Ioo_mem_nhds (by linarith [hδ x hx]) (by linarith [hδ x hx])
    refine (I.finite_toSet.biUnion (t := fun x =>
      {t | t ∈ Ioo (x - δ x) (x + δ x) ∧ z t = z u}) fun x hx => ?_).subset fun t ht => ?_
    · refine Set.Subsingleton.finite fun a ha b hb => ?_
      exact hinj x (hI x hx) (Ioo_subset_Icc_self ha.1) (Ioo_subset_Icc_self hb.1)
        (ha.2.trans hb.2.symm)
    · have := hcov ht.1
      simp only [mem_iUnion] at this ⊢
      obtain ⟨x, hx, h1⟩ := this
      exact ⟨x, hx, h1, ht.2⟩
  have hzco : ∀ a b, Co z z a b → z b = z a := by
    rintro a b ⟨u1, hu1, σ, rfl, hσ⟩
    exact hσ.pos a ⟨le_rfl, hu1.le⟩
  set S : Set ℝ := {t | t ∈ Ioc u v ∧ Co z z u t} with hS
  have hSf : S.Finite := hfin.subset fun t ht => ⟨Ioc_subset_Icc_self ht.1, hzco _ _ ht.2⟩
  obtain ⟨t, htS, hmin⟩ := Set.exists_min_image S id hSf ⟨v, ⟨huv, le_rfl⟩, hco⟩
  have hut : u < t := htS.1.1
  have htco : Co z z u t := htS.2
  have hzt : z t = z u := hzco _ _ htco
  obtain ⟨f, fc, fm, fu, fp⟩ := chase hz hfl nl hu hut htco
  set τ := t - u with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  have fmap : MapsTo f (Ici u) (Ici u) := fun r hr => le_trans hr (fp r hr).2.le
  -- iterates
  have imap : ∀ n, MapsTo f^[n] (Ici u) (Ici u) := fun n => fmap.iterate n
  have icont : ∀ n, ContinuousOn f^[n] (Ici u) := fun n => fc.iterate fmap n
  have imono : ∀ n, StrictMonoOn f^[n] (Ici u) := by
    intro n
    induction n with
    | zero => exact fun a _ b _ hab => hab
    | succ n ih =>
      intro a ha b hb hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact fm (imap n ha) (imap n hb) (ih ha hb hab)
  have iz : ∀ n, ∀ r ∈ Ici u, z (f^[n] r) = z r := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro r hr
      rw [Function.iterate_succ_apply', (fp _ (imap n hr)).1, ih r hr]
  set A : ℕ → ℝ := fun n => f^[n] u with hA
  have Au : ∀ n, u ≤ A n := fun n => imap n self_mem_Ici
  have Asucc : ∀ n, A (n + 1) = f (A n) := fun n => Function.iterate_succ_apply' f n u
  have Amono : StrictMono A := strictMono_nat_of_lt_succ fun n => by
    rw [Asucc]; exact (fp _ (Au n)).2
  have At : ∀ n, f^[n] t = A (n + 1) := fun n => by
    show f^[n] t = f^[n + 1] u
    rw [Function.iterate_succ_apply, fu]
  have Atop : ∀ y, ∃ n, y < A (n + 1) := by
    intro y
    by_contra hcon
    push Not at hcon
    have hb : BddAbove (range A) := ⟨y, by
      rintro _ ⟨n, rfl⟩
      exact (Amono n.lt_succ_self).le.trans (hcon n)⟩
    have hL := tendsto_atTop_ciSup Amono.monotone hb
    set L := ⨆ n, A n
    have huL : u ≤ L := le_ciSup hb 0
    have h1 : Tendsto (fun n => f (A n)) atTop (𝓝 (f L)) :=
      (fc L huL).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hL, Eventually.of_forall Au⟩)
    have h2 : Tendsto (fun n => f (A n)) atTop (𝓝 L) :=
      (hL.comp (tendsto_add_atTop_nat 1)).congr Asucc
    have := tendsto_nhds_unique h1 h2
    exact (fp L huL).2.ne' this
  -- the change of time
  set N : ℝ → ℕ := fun r => ⌊(r - u) / τ⌋₊ with hN
  set ψ : ℝ → ℝ := fun r => if u ≤ r then f^[N r] (r - N r * τ) else r with hψ
  have split : ∀ r, u ≤ r → u + N r * τ ≤ r ∧ r < u + (N r + 1) * τ := by
    intro r hr
    have h0 : 0 ≤ (r - u) / τ := div_nonneg (by linarith) hτ0.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((r - u) / τ)
    rw [le_div_iff₀ hτ0] at h1
    rw [div_lt_iff₀ hτ0] at h2
    show u + (⌊(r - u) / τ⌋₊ : ℝ) * τ ≤ r ∧ r < u + ((⌊(r - u) / τ⌋₊ : ℝ) + 1) * τ
    constructor <;> linarith
  have piece : ∀ r, u ≤ r → r - N r * τ ∈ Ico u t := by
    intro r hr
    obtain ⟨h1, h2⟩ := split r hr
    rw [add_mul, one_mul] at h2
    exact ⟨by linarith, by rw [hτ] at h2 ⊢; linarith⟩
  have ψon : ∀ r, u ≤ r → ψ r = f^[N r] (r - N r * τ) := fun r hr => if_pos hr
  have ψlt : ∀ r, u ≤ r → A (N r) ≤ ψ r ∧ ψ r < A (N r + 1) := by
    intro r hr
    have h1 := piece r hr
    rw [ψon r hr, ← At]
    exact ⟨(imono _).monotoneOn self_mem_Ici h1.1 h1.1, imono _ h1.1 hut.le h1.2⟩
  have ψmono : StrictMono ψ := by
    intro a b hab
    by_cases ha : u ≤ a
    · have hb := ha.trans hab.le
      have hNm : N a ≤ N b := Nat.floor_le_floor
        (div_le_div_of_nonneg_right (by linarith) hτ0.le)
      rcases hNm.eq_or_lt with e | hlt
      · rw [ψon a ha, ψon b hb, ← e]
        refine imono _ (piece a ha).1 ?_ (by linarith)
        rw [e]; exact (piece b hb).1
      · exact (ψlt a ha).2.trans_le ((Amono.monotone hlt).trans (ψlt b hb).1)
    · have ea : ψ a = a := if_neg ha
      by_cases hb : u ≤ b
      · rw [ea]
        exact (not_le.1 ha).trans_le ((Au _).trans (ψlt b hb).1)
      · rw [ea, show ψ b = b from if_neg hb]; exact hab
  have ψsurj : Function.Surjective ψ := by
    intro y
    by_cases hy : u ≤ y
    swap
    · exact ⟨y, if_neg hy⟩
    classical
    set n := Nat.find (Atop y) with hn
    have h2 : y < A (n + 1) := Nat.find_spec (Atop y)
    have h1 : A n ≤ y := by
      rcases Nat.eq_zero_or_pos n with e | e
      · rw [e]; exact hy
      · have := Nat.find_min (Atop y) (show n - 1 < n by omega)
        rw [show n - 1 + 1 = n by omega] at this
        exact not_lt.1 this
    have hmem : y ∈ f^[n] '' Icc u t := by
      refine intermediate_value_Icc hut.le ((icont n).mono Icc_subset_Ici_self) ⟨h1, ?_⟩
      rw [At]; exact h2.le
    obtain ⟨x, hx, ex⟩ := hmem
    have hxt : x < t := hx.2.lt_of_ne fun e => by
      rw [e, At] at ex; exact h2.ne' ex
    have hr : u ≤ x + n * τ := le_add_of_le_of_nonneg hx.1 (by positivity)
    have hNr : N (x + n * τ) = n := by
      refine (Nat.floor_eq_iff (div_nonneg (by linarith) hτ0.le)).2 ⟨?_, ?_⟩
      · rw [le_div_iff₀ hτ0]; linarith [hx.1]
      · rw [div_lt_iff₀ hτ0, add_mul, one_mul]; linarith
    refine ⟨x + n * τ, ?_⟩
    rw [ψon _ hr, hNr, add_sub_cancel_right]
    exact ex
  have ψc : Continuous ψ := (ψmono.orderIsoOfSurjective ψ ψsurj).continuous
  -- the loop
  set c : ℝ → ℂ := fun r => z (u + τ * Int.fract ((r - u) / τ)) with hc
  have cc : Continuous c := by
    have h1 : Continuous ((fun x => z (u + τ * x)) ∘ Int.fract) := by
      refine ContinuousOn.comp_fract''
        (hz.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousOn ?_
      show z (u + τ * 0) = z (u + τ * 1)
      rw [mul_zero, add_zero, mul_one, hτ, add_sub_cancel, hzt]
    exact h1.comp ((continuous_id.sub continuous_const).div_const τ)
  have cper : Function.Periodic c τ := by
    intro r
    show z (u + τ * Int.fract ((r + τ - u) / τ)) = z (u + τ * Int.fract ((r - u) / τ))
    rw [show (r + τ - u) / τ = (r - u) / τ + 1 by field_simp; ring, Int.fract_add_one]
  have cψ : ∀ r, u ≤ r → c r = z (ψ r) := by
    intro r hr
    have h0 : 0 ≤ (r - u) / τ := div_nonneg (by linarith) hτ0.le
    have e1 : u + τ * Int.fract ((r - u) / τ) = r - N r * τ := by
      have e2 : (⌊(r - u) / τ⌋ : ℝ) = (N r : ℝ) := by
        show (⌊(r - u) / τ⌋ : ℝ) = (⌊(r - u) / τ⌋₊ : ℝ)
        exact (natCast_floor_eq_intCast_floor h0).symm
      rw [Int.fract, e2]
      field_simp
      ring
    show z _ = z _
    rw [e1, ψon r hr, iz _ _ (piece r hr).1]
  have cfl : ∀ r, Fl hk hG F φ w p h c r := by
    have high : ∀ r, u < r → Fl hk hG F φ w p h c r := by
      intro r hr
      have hpos : 0 < ψ r := hu.trans_le ((Au _).trans (ψlt r hr.le).1)
      refine Fl.congr (fl_time ψc ψmono (hfl _ hpos)) ?_
      filter_upwards [Ioi_mem_nhds hr] with q hq
      exact cψ q hq.le
    intro r
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - r) / τ)
    rw [div_lt_iff₀ hτ0] at hn
    have h1 := fl_time (u := c) (c := fun q => q + n * τ) (t := r)
      (continuous_id.add continuous_const) (fun _ _ hab => by dsimp only; linarith)
      (high (r + n * τ) (by linarith))
    exact Fl.congr h1 (Eventually.of_forall fun q => (cper.nat_mul n q).symm)
  refine ⟨c, τ, hτ0, u, hu, ψ, cc, cper, ψc, ψmono, cψ, cfl, fun a b hab => ?_⟩
  -- no two times of one period run on alike
  have cz : ∀ r ∈ Icc u t, c r = z r := by
    intro r hr
    rcases hr.2.lt_or_eq with hlt | e
    · have e0 : N r = 0 := Nat.floor_eq_zero.2 ((div_lt_one hτ0).2 (by rw [hτ]; linarith))
      rw [cψ r hr.1, ψon r hr.1, e0]
      simp
    · rw [e, show t = u + τ by rw [hτ]; ring, cper, show u + τ = t by rw [hτ]; ring, hzt,
        cψ u le_rfl, ψon u le_rfl]
      have e0 : N u = 0 := Nat.floor_eq_zero.2 (by simp)
      rw [e0]
      simp
  have key : ∀ a b, a ∈ Ico u t → b ∈ Ico u t → a < b → Co z z a b → False := by
    intro a b ha hb hab hcab
    have no : ∀ q, q ∈ Ioo u t → Co z z u q → False := by
      intro q hq hcq
      exact absurd (hmin q ⟨⟨hq.1, hq.2.le.trans htS.1.2⟩, hcq⟩) (not_le.2 hq.2)
    rcases ha.1.eq_or_lt with e | hua
    · rw [← e] at hcab hab
      exact no b ⟨hab, hb.2⟩ hcab
    have ha0 : 0 < a := hu.trans hua
    obtain ⟨g, gc, gm, ga, gp⟩ := chase hz hfl nl ha0 hab hcab
    have hsub : Ici a ⊆ Ici u := Ici_subset_Ici.2 hua.le
    have gfa : g a < f a := by
      rw [ga]
      have := fm self_mem_Ici hua.le hua
      rw [fu] at this
      exact hb.2.trans this
    have gf : ∀ r ≥ a, g r < f r := by
      intro r hr
      by_contra hle
      have h0 : (0 : ℝ) ∈ Icc (f r - g r) (f a - g a) :=
        ⟨by linarith [not_lt.1 hle], by linarith⟩
      have hcont : ContinuousOn (fun q => f q - g q) (Icc a r) :=
        ((fc.mono hsub).sub gc).mono Icc_subset_Ici_self
      obtain ⟨q, hq, eq⟩ := intermediate_value_Icc' hr hcont h0
      have := follow_eq hz hfl ha0 hq.1 (fc.mono hsub) gc
        (fun x hx => fp x (hsub hx)) gp (sub_eq_zero.1 eq)
      exact gfa.ne' this
    have hat : a ≤ t := ha.2.le
    have h1 : f u < g t := by rw [fu]; exact (gp t hat).2
    have h2 : g t < f t := gf t hat
    obtain ⟨q, hq, eq⟩ := intermediate_value_Ioo hut.le (fc.mono Icc_subset_Ici_self) ⟨h1, h2⟩
    refine no q hq ((htco.trans (co_of_follow hat gc gm fun x hx => (gp x hx).1)).trans ?_)
    rw [← eq]
    exact (co_of_follow hq.1.le fc fm fun x hx => (fp x hx).1).symm
  -- reduction to one period
  have red : ∀ a : ℝ, ∃ m : ℤ, a - m * τ ∈ Ico u t := by
    intro a
    refine ⟨⌊(a - u) / τ⌋, ?_⟩
    have h1 := Int.floor_le ((a - u) / τ)
    have h2 := Int.lt_floor_add_one ((a - u) / τ)
    rw [le_div_iff₀ hτ0] at h1
    rw [div_lt_iff₀ hτ0, add_mul, one_mul] at h2
    exact ⟨by linarith, by rw [hτ] at h2 ⊢; linarith⟩
  obtain ⟨m, hm⟩ := red a
  obtain ⟨n, hn⟩ := red b
  have h1 := co_shift (cper.int_mul m) (cper.int_mul n) hab
  have toz : ∀ a b, a ∈ Ico u t → b ∈ Ico u t → Co c c a b → Co z z a b := by
    rintro a b ha hb ⟨u1, hu1, σ, rfl, hσ⟩
    have h1 : ∀ᶠ r in 𝓝[Icc a u1] a, σ r < t :=
      (hσ.cont a ⟨le_rfl, hu1.le⟩).eventually (Iio_mem_nhds hb.2)
    obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    set u2 := min (min u1 t) (a + η / 2) with hu2
    have hau2 : a < u2 := lt_min (lt_min hu1 ha.2) (by linarith)
    have hsub : Icc a u2 ⊆ Icc a u1 :=
      Icc_subset_Icc le_rfl ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨u2, hau2, σ, rfl, hσ.cont.mono hsub, hσ.mono.mono hsub, fun r hr => ?_⟩
    have hrt : r ≤ t := hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hσr : σ r < t := h2 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2.trans (min_le_right _ _)], hsub hr⟩
    have hσu : u ≤ σ r := hb.1.trans
      (hσ.mono.monotoneOn ⟨le_rfl, hu1.le⟩ (hsub hr) hr.1)
    rw [← cz (σ r) ⟨hσu, hσr.le⟩, ← cz r ⟨ha.1.trans hr.1, hrt⟩]
    exact hσ.pos r (hsub hr)
  have h2 := toz _ _ hm hn h1
  have heq : a - m * τ = b - n * τ := by
    rcases lt_trichotomy (a - m * τ) (b - n * τ) with hlt | e | hlt
    · exact (key _ _ hm hn hlt h2).elim
    · exact e
    · exact (key _ _ hn hm hlt h2.symm).elim
  exact ⟨n - m, by push_cast; linarith⟩

/-- **Two arcs on top of each other: the line runs round a loop.** -/
theorem loop_of_shared {z : ℝ → ℂ} (hz : Continuous z) (hfl : ∀ t > 0, Fl hk hG F φ w p h z t)
    (nl : ∀ r > 0, ¬Tendsto (fun r => Complex.exp (z r)) atTop (𝓝 (Complex.exp (z r))))
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hdis : b < c ∨ d < a)
    (hsh : z '' Icc a b ⊆ z '' Icc c d) :
    ∃ l : ℝ → ℂ, ∃ τ > 0, ∃ s > 0, ∃ ψ : ℝ → ℝ, Continuous l ∧ Function.Periodic l τ ∧
      Continuous ψ ∧ StrictMono ψ ∧ (∀ r, s ≤ r → l r = z (ψ r)) ∧
      (∀ r, Fl hk hG F φ w p h l r) ∧ (∀ x y, Co l l x y → ∃ n : ℤ, y - x = n * τ) := by
  obtain ⟨u, v, hu, huv, hco⟩ := co_of_shared hz hfl ha hab hc hdis hsh
  exact loop_of_co hz hfl nl hu huv hco

end IGBlueprint.Lib.PrintedEscape
