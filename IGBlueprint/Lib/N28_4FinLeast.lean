import IGBlueprint.Lib.N28_4FinProp

/-!
# Node 28.4: the first permanent merger

Two transient paths from distinct seeds, neither passing through the seed of the other, which
have a common terminal part, have a least pair of merging times (`exists_least`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin

variable {x y : ℝ → ℂ} {z w : ℂ} {s t s' t' : ℝ}

theorem mat_self_le (hy : Ridge y w) (h : Mat y y t t') (hlt : t < t') : False := by
  obtain ⟨e, he⟩ := h
  -- the last visit of the starting point
  let F := {r | r ∈ Ici t ∧ y r = y t}
  have hFc : IsClosed F := isClosed_Ici.inter (isClosed_eq hy.cont continuous_const)
  have hFb : BddAbove F := by
    have hev := (tendsto_norm_cobounded_atTop.comp hy.top).eventually_gt_atTop ‖y t‖
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine ⟨M, fun r hr => ?_⟩
    by_contra hcon
    have := hM r (not_le.1 hcon).le
    rw [Function.comp_apply, hr.2] at this
    exact lt_irrefl _ this
  have hFn : F.Nonempty := ⟨t, self_mem_Ici, rfl⟩
  set m := sSup F
  have hm : m ∈ F := hFc.csSup_mem hFn hFb
  have htm : t ≤ m := hm.1
  let φ : ℝ → ℝ := fun r => if h : t ≤ r then e ⟨r, h⟩ else t'
  have hφ : ∀ r (h : t ≤ r), φ r = e ⟨r, h⟩ := fun r h => dite_eq_left h
  have hφt : φ t = t' := (hφ t le_rfl).trans (iso_base e)
  have hφge : ∀ r, t ≤ r → t' ≤ φ r := fun r h => by rw [hφ r h]; exact (e ⟨r, h⟩).2
  have hφy : ∀ r, t ≤ r → y (φ r) = y r := fun r h => by rw [hφ r h]; exact he ⟨r, h⟩
  have hφc : ContinuousOn φ (Ici t) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Ici t).domRestrict φ = fun r => ((e r : Ici t') : ℝ) := by
      funext r; exact hφ r r.2
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  have h1 : φ m ≤ m := le_csSup hFb ⟨hlt.le.trans (hφge m htm), (hφy m htm).trans hm.2⟩
  -- and the inverse gives the converse bound
  have h2 : m ≤ φ m := by
    have hmt' : t' ≤ m := (hφge m htm).trans h1
    set q := e.symm ⟨m, hmt'⟩ with hq
    have hqm : e q = ⟨m, hmt'⟩ := e.apply_symm_apply _
    have hyq : y q = y t := by
      rw [← he q, hqm]; exact hm.2
    have : (q : ℝ) ≤ m := le_csSup hFb ⟨q.2, hyq⟩
    have h3 := e.monotone (show q ≤ ⟨m, htm⟩ from this)
    rw [hqm] at h3
    rw [hφ m htm]
    exact h3
  -- fixed times are open to the left and closed
  let H := {r | r ∈ Icc t m ∧ φ r = r}
  have hHc : IsClosed H := by
    have hc : ContinuousOn (fun r => φ r - r) (Icc t m) :=
      (hφc.mono Icc_subset_Ici_self).sub continuousOn_id
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp only [H, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, sub_eq_zero]
  have hHb : BddBelow H := ⟨t, fun r hr => hr.1.1⟩
  have hf := hHc.csInf_mem ⟨m, ⟨htm, le_rfl⟩, le_antisymm h1 h2⟩ hHb
  set f := sInf H
  rcases hf.1.1.lt_or_eq with htf | htf
  · obtain ⟨N, hN, hi⟩ := inj_nhds (hy.arc f)
    have c1 : ContinuousAt φ f := (hφc f htf.le).continuousAt (Ici_mem_nhds htf)
    have e1 : ∀ᶠ r in 𝓝 f, φ r ∈ N := c1.eventually_mem (by rw [hf.2]; exact hN)
    have e2 : ∀ᶠ r in 𝓝[<] f, φ r ∈ N ∧ r ∈ N ∧ r ∈ Ioo t f := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds hN,
        Ioo_mem_nhdsLT htf] with r r1 r2 r3 using ⟨r1, r2, r3⟩
    obtain ⟨r, r1, r2, r3⟩ := e2.exists
    have : r ∈ H := ⟨⟨r3.1.le, r3.2.le.trans hf.1.2⟩, hi r1 r2 (hφy r r3.1.le)⟩
    exact absurd (csInf_le hHb this) (not_le.2 r3.2)
  · have h3 : φ f = f := hf.2
    rw [← htf, hφt] at h3
    exact hlt.ne' h3

theorem mat_self (hy : Ridge y w) (h : Mat y y t t') : t = t' := by
  rcases lt_trichotomy t t' with hl | he | hl
  · exact (mat_self_le hy h hl).elim
  · exact he
  · exact (mat_self_le hy h.symm hl).elim

theorem mat_unique (hy : Ridge y w) (h : Mat x y s t) (h' : Mat x y s t') : t = t' :=
  mat_self hy (h.symm.trans h')

theorem mat_lt (hy : Ridge y w) (h : Mat x y s t) (h' : Mat x y s' t') (hs : s < s') : t < t' := by
  obtain ⟨u, -, hu, hlt⟩ := h.later hs.le
  rw [mat_unique hy h' hu]
  exact hlt hs

/-- **The least pair of merging times.** -/
theorem exists_least (hx : Ridge x z) (hy : Ridge y w) (hzw : z ≠ w) (hxw : ∀ s, x s ≠ w)
    (hyz : ∀ t, y t ≠ z) (h : ∃ s t, Mat x y s t) :
    ∃ s t, Mat x y s t ∧ ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t' := by
  classical
  obtain ⟨s₀, t₀, h₀⟩ := h
  let A := {s | ∃ t, Mat x y s t}
  have hup : ∀ s ∈ A, ∀ s', s ≤ s' → s' ∈ A := fun s ⟨t, h⟩ s' hs => by
    obtain ⟨u, -, hu, -⟩ := h.later hs
    exact ⟨u, hu⟩
  have hch : ∀ s, ∃ t, s ∈ A → Mat x y s t := fun s => by
    by_cases hs : s ∈ A
    · obtain ⟨t, ht⟩ := hs; exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose T hT using hch
  have hTm : StrictMonoOn T A := fun p hp q hq hpq => mat_lt hy (hT p hp) (hT q hq) hpq
  have hTp : ∀ p ∈ A, y (T p) = x p := fun p hp => (hT p hp).pos.symm
  have hfin : ∀ a, (∃ t, Mat x y a t) → (∀ s' ∈ A, a ≤ s') →
      ∃ s t, Mat x y s t ∧ ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t' := by
    rintro a ⟨t, ht⟩ hl
    refine ⟨a, t, ht, fun s' t' h' => ⟨hl s' ⟨t', h'⟩, ?_⟩⟩
    rcases (hl s' ⟨t', h'⟩).lt_or_eq with h1 | rfl
    · exact (mat_lt hy ht h' h1).le
    · exact (mat_unique hy ht h').le
  by_cases hb : BddBelow A
  · set a := sInf A
    have hle : ∀ s' ∈ A, a ≤ s' := fun s' hs => csInf_le hb hs
    have hIoi : Ioi a ⊆ A := fun q hq => by
      obtain ⟨p, hp, hpq⟩ := exists_lt_of_csInf_lt (s := A) ⟨s₀, t₀, h₀⟩ hq
      exact hup p hp q hpq.le
    by_cases ha : a ∈ A
    · exact hfin a ha hle
    exfalso
    have hTm' : StrictMonoOn T (Ioi a) := hTm.mono hIoi
    have hxa : Tendsto x (𝓝[>] a) (𝓝 (x a)) := (hx.cont.tendsto a).mono_left nhdsWithin_le_nhds
    have hyT : Tendsto (fun q => y (T q)) (𝓝[>] a) (𝓝 (x a)) := by
      refine hxa.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq using (hTp q (hIoi hq)).symm
    by_cases hTb : BddBelow (T '' Ioi a)
    · set b := sInf (T '' Ioi a)
      have hTt : Tendsto T (𝓝[>] a) (𝓝 b) := hTm'.monotoneOn.tendsto_nhdsGT hTb
      have hyb : y b = x a := tendsto_nhds_unique ((hy.cont.tendsto b).comp hTt) hyT
      have hbT : ∀ q ∈ Ioi a, b < T q := fun q hq => by
        obtain ⟨p, hap, hpq⟩ := exists_between (mem_Ioi.1 hq)
        exact (csInf_le hTb ⟨p, hap, rfl⟩).trans_lt (hTm' hap hq hpq)
      let f : Ici a → Ici b := fun q => if h : a < q then ⟨T q, (hbT q h).le⟩ else ⟨b, self_mem_Ici⟩
      have f1 : ∀ q : Ici a, ∀ h : a < q, f q = ⟨T q, (hbT q h).le⟩ := fun q h => dite_eq_left h
      have f2 : f ⟨a, self_mem_Ici⟩ = ⟨b, self_mem_Ici⟩ := dite_eq_right (lt_irrefl a)
      have hf : StrictMono f := by
        intro p q hpq
        have hq : a < q := lt_of_le_of_lt p.2 hpq
        rw [f1 q hq]
        rcases (show a ≤ (p : ℝ) from p.2).lt_or_eq with hp | hp
        · rw [f1 p hp]; exact hTm' hp hq hpq
        · have : p = ⟨a, self_mem_Ici⟩ := Subtype.ext hp.symm
          rw [this, f2]; exact hbT q hq
      have hfs : Function.Surjective f := by
        intro r
        rcases (show b ≤ (r : ℝ) from r.2).lt_or_eq with hr | hr
        · obtain ⟨_, ⟨p, hp, rfl⟩, hpr⟩ := exists_lt_of_csInf_lt
            ((nonempty_Ioi (a := a)).image T) hr
          obtain ⟨q, hpq, hq, -⟩ := (hT p (hIoi hp)).symm.later hpr.le
          have haq : a < q := lt_of_lt_of_le hp hpq
          refine ⟨⟨q, haq.le⟩, ?_⟩
          rw [f1 _ haq]
          exact Subtype.ext (mat_unique hy (hT q (hIoi haq)) hq.symm)
        · exact ⟨⟨a, self_mem_Ici⟩, by rw [f2]; exact Subtype.ext hr⟩
      refine ha ⟨b, hf.orderIsoOfSurjective f hfs, fun r => ?_⟩
      rw [StrictMono.coe_orderIsoOfSurjective]
      rcases (show a ≤ (r : ℝ) from r.2).lt_or_eq with hr | hr
      · rw [f1 r hr]; exact hTp r (hIoi hr)
      · have : r = ⟨a, self_mem_Ici⟩ := Subtype.ext hr.symm
        rw [this, f2]; exact hyb
    · have hTt : Tendsto T (𝓝[>] a) atBot := by
        refine tendsto_atBot.2 fun M => ?_
        rw [not_bddBelow_iff] at hTb
        obtain ⟨_, ⟨p, hp, rfl⟩, hpM⟩ := hTb M
        filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.1 hp)] with q hq
        exact ((hTm' hq.1 hp hq.2).trans hpM).le
      exact hxw a (tendsto_nhds_unique hyT (hy.bot.comp hTt))
  · exfalso
    have hA : ∀ q, q ∈ A := fun q => by
      rw [not_bddBelow_iff] at hb
      obtain ⟨p, hp, hpq⟩ := hb q
      exact hup p hp q hpq.le
    have hTm' : Monotone T := fun p q hpq => hTm.monotoneOn (hA p) (hA q) hpq
    have hyT : Tendsto (fun q => y (T q)) atBot (𝓝 z) :=
      hx.bot.congr fun q => (hTp q (hA q)).symm
    by_cases hTb : BddBelow (range T)
    · have hTt := tendsto_atBot_ciInf hTm' hTb
      exact hyz _ (tendsto_nhds_unique ((hy.cont.tendsto _).comp hTt) hyT)
    · have hTt : Tendsto T atBot atBot := by
        refine tendsto_atBot_atBot_of_monotone hTm' fun M => ?_
        rw [not_bddBelow_iff] at hTb
        obtain ⟨_, ⟨p, rfl⟩, hpM⟩ := hTb M
        exact ⟨p, hpM.le⟩
      exact hzw (tendsto_nhds_unique hyT (hy.bot.comp hTt))

/-- The merger of the directed curves is the least pair of tail pairs, attained inside. -/
theorem isLeast_merger (hx : Ridge x z) (hy : Ridge y w) (h : Mat x y s t)
    (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t') :
    IsLeast ((crv x z).tailPairs (crv y w)) (ck hx s, ck hy t) ∧
      (crv x z).merger (crv y w) = (ck hx s, ck hy t) := by
  have h1 : IsLeast ((crv x z).tailPairs (crv y w)) (ck hx s, ck hy t) := by
    refine ⟨(mem_tailPairs hx hy).2 ⟨s, t, h, rfl⟩, fun p hp => ?_⟩
    obtain ⟨s', t', h', rfl⟩ := (mem_tailPairs hx hy).1 hp
    exact ⟨(ck_strictMono hx).monotone (hl s' t' h').1, (ck_strictMono hy).monotone (hl s' t' h').2⟩
  exact ⟨h1, (Classical.epsilon_spec (p := IsLeast ((crv x z).tailPairs (crv y w))) ⟨_, h1⟩).unique h1⟩

theorem run_before (hx : Ridge x z) {p : Sph} (hp : p ∈ (crv x z).run '' Ico 0 (ck hx s)) :
    p = pt z ∨ ∃ r < s, p = pt (x r) := by
  obtain ⟨q, hq, rfl⟩ := hp
  rcases hq.1.lt_or_eq with h0 | h0
  · obtain ⟨r, rfl⟩ := exists_ck hx ⟨h0, hq.2.trans (ck_mem hx s).2⟩
    exact Or.inr ⟨r, (ck_strictMono hx).lt_iff_lt.1 hq.2, run_ck hx r⟩
  · rw [← h0]; exact Or.inl (run_zero hx)

/-- When every meeting is a merger and the paths are simple, the join is clean. -/
theorem cleanJoin_of (hx : Ridge x z) (hy : Ridge y w) (hzw : z ≠ w) (hxw : ∀ s, x s ≠ w)
    (hyz : ∀ t, y t ≠ z) (hxz : ∀ s, x s ≠ z) (hyw : ∀ t, y t ≠ w)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (hm : ∀ s t, x s = y t → Mat x y s t) (h : Mat x y s t)
    (hl : ∀ s' t', Mat x y s' t' → s ≤ s' ∧ t ≤ t') : (crv x z).cleanJoin (crv y w) := by
  have hpt : ∀ {a b : ℂ}, pt a = pt b → a = b := fun h => OnePoint.coe_injective h
  unfold Curve.cleanJoin
  rw [(isLeast_merger hx hy h hl).2]
  refine ⟨Set.disjoint_left.2 fun p hp hq => ?_, fun hp => ?_, fun hp => ?_⟩
  · rcases run_before hx hp with rfl | ⟨r, hr, rfl⟩ <;>
      rcases run_before hy hq with h1 | ⟨q, hq, h1⟩
    · exact hzw (hpt h1)
    · exact hyz q (hpt h1).symm
    · exact hxw r (hpt h1)
    · exact absurd (hl r q (hm r q (hpt h1))).1 (not_le.2 hr)
  · have h2 := run_before hx hp
    rw [run_ck] at h2
    rcases h2 with h1 | ⟨r, hr, h1⟩
    · exact hxz s (hpt h1)
    · exact hr.ne (ix (hpt h1)).symm
  · have h2 := run_before hy hp
    rw [run_ck] at h2
    rcases h2 with h1 | ⟨r, hr, h1⟩
    · exact hyw t (hpt h1)
    · exact hr.ne (iy (hpt h1)).symm

end IGBlueprint.Lib.N28_4Fin
