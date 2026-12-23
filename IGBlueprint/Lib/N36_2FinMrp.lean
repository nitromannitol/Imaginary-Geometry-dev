import IGBlueprint.Lib.N36_2FinMrk

/-!
# Node 36.2, step `MarkStep`: the proof

`markStep' : MarkStep'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

/-- The radial path is complete, valid, and converges to its target. -/
def Conv (r : Radial) : Prop := r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)

/-- **The projection at a mark**, if the radial path converges to its target. -/
def MarkStep' : Prop := ∀ K k u q L R c e X, 4 < K → k = dual K → Sites q u → Geo k q L R c → Chn k u q L R c e X →
  ∀ i l y g, c.through (q i) < c.through u → Fit k (L i) (R i) l → At l (q i) u y →
    Match K e (e.A (c.through (q i))) (q i) u y l g → Conv (radialTarget K .bare y g) →
      (l.traversalOf (q i) (c.side (q i) .right)).projectsTo half (pt y) (targetBranch K .bare (pt y) g)

/-- The projection to the unit interval. -/
abbrev pI (x : ℝ) : I := projIcc 0 1 zero_le_one x

theorem usr_tend : Tendsto usr atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  unfold usr
  have : 1 + s ≠ 0 := by linarith
  field_simp; ring

theorem usr_cont {s : ℝ} (h : 0 ≤ s) : ContinuousAt usr s := by
  unfold usr
  exact continuousAt_id.div (by fun_prop) (by linarith)

/-- **The projection at a mark.** -/
theorem markStep' : MarkStep' := by
  intro K k u q L R c e X hK hk hS G C i l y g hi hl hy M hg'
  have H := C.lev hS G
  have hg : Good (radialTarget K .bare y g) := ⟨hg'.1, hg'.2.1, hg'.2.2, M.cont H⟩
  set r := radialTarget K .bare y g with hr
  obtain ⟨n, hn⟩ := hS.mem
  have hy₁ : At l (q i) (q n) y := by rw [hn]; exact hy
  obtain ⟨γ, K₀⟩ := link G hl.1
  obtain ⟨⟨hu, -⟩, -, -⟩ := disk_data G hl.1
  set A := l.traversalOf (q i) (c.side (q i) .right) with hA
  set f := l.chartAt (q i) with hf
  set z := q i with hz
  have hyh : pt y ∈ half := ⟨y, hy.1, rfl⟩
  obtain ⟨s₁, h1, h2⟩ := at_time hS G hl.1 K₀ hy₁
  rw [hn] at h2
  have hum : tm c z (γ s₁) = c.through u ∧ (γ s₁ : ℝ) < 1 := by
    have h3 := usr_mem (sub_pos.2 hi).le
    have h4 : (γ s₁ : ℝ) = usr (c.through u - c.through z) := h2
    refine ⟨?_, h4 ▸ h3.2⟩
    show c.through z + _ = _
    rw [h4, usr_inv (sub_pos.2 hi).le]; ring
  have hwm : u ∈ points (l.window z) := by
    have := at_mem hy₁ K₀
    rwa [hn] at this
  have hw := window_rm hS G hl.1 hwm
  have hb : targetBranch K .bare (pt y) g = r.path.map (diskToHalf y) := by
    have h3 : y ∈ IGBlueprint.H := hy.1
    have h4 : pt y ≠ pt 0 := fun e => by
      have h5 : (0:ℝ) < y.im := h3
      rw [OnePoint.coe_injective e] at h5; simp at h5
    unfold targetBranch
    rw [ite_eq_right h4, ite_eq_right (show ¬ pt y = pole from OnePoint.coe_ne_infty _), ite_eq_left hyh]; rfl
  rw [hb]
  set b := r.path.map (diskToHalf y) with hbd
  obtain ⟨E, hE⟩ := branch_clock hg hy.1
  have hEnd : Ends b (pt y) := by
    have h3 := (radial_end hg.1 hg.2.1 hg.2.2.1).map (N59_2Fin.continuous_diskToHalf y hy.1) (inj_toHalf hy.1)
    rwa [toHalf_zero] at h3
  have hne0 : pt y ≠ pt 0 := fun e => by
    have h5 : (0:ℝ) < y.im := hy.1
    rw [OnePoint.coe_injective e] at h5; simp at h5
  -- the visit of the mark
  have hx1 : A.run s₁ = pt y := by
    have : (s₁ : ℝ) ∈ A.times (pt y) := by rw [show A.times (pt y) = {(s₁:ℝ)} from h1]; rfl
    exact this.2
  have hx2 : ∀ t : ℝ, 0 ≤ t → t < s₁ → A.run t ≠ pt y := fun t h3 h4 e => by
    have : t ∈ A.times (pt y) := ⟨⟨h3, h4.le.trans s₁.2.2⟩, e⟩
    rw [show A.times (pt y) = {(s₁:ℝ)} from h1] at this
    exact h4.ne this
  have hs0 : 0 < (s₁ : ℝ) := lt_of_le_of_ne s₁.2.1 fun h => hne0 (by
    rw [← hx1, ← h]; exact K₀.start)
  set s₀ := e.A (c.through z) with hs₀
  set T : I → ℝ := fun σ => tm c z (γ σ) with hT
  have hg1 : ∀ σ < s₁, (γ σ : ℝ) < 1 := fun σ h => (show (γ σ : ℝ) < γ s₁ from K₀.mono h).trans hum.2
  have hT0 : ∀ σ < s₁, c.through z ≤ T σ := fun σ h => le_add_of_nonneg_right (inv_nonneg (γ σ).2.1 (hg1 σ h))
  have hTl : ∀ σ σ', σ < σ' → σ' ≤ s₁ → T σ < T σ' := fun σ σ' h h' => by
    have h3 : (γ σ' : ℝ) < 1 := (show (γ σ' : ℝ) ≤ γ s₁ from K₀.mono.monotone h').trans_lt hum.2
    exact add_lt_add_right (inv_lt (show (γ σ : ℝ) < γ σ' from K₀.mono h) h3) _
  have hTu : ∀ σ < s₁, T σ < c.through u := fun σ h => hum.1 ▸ hTl σ s₁ h le_rfl
  have hTm : ∀ σ σ', σ ≤ σ' → σ' < s₁ → T σ ≤ T σ' := fun σ σ' h h' => by
    rcases h.lt_or_eq with h3 | rfl
    · exact (hTl _ _ h3 h'.le).le
    · exact le_rfl
  have hlev : ∀ σ < s₁, 0 ≤ e.A (T σ) - s₀ := fun σ h => sub_nonneg.2 (H.mono hi (hTu σ h) (hT0 σ h))
  set v : I → I := fun σ => pI (usr (e.A (T σ) - s₀)) with hv
  have hv1 : ∀ σ < s₁, (v σ : ℝ) = usr (e.A (T σ) - s₀) := fun σ h => by
    have := usr_mem (hlev σ h)
    show ((projIcc 0 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ this.1]
  have hv2 : ∀ σ < s₁, (v σ : ℝ) < 1 := fun σ h => hv1 σ h ▸ (usr_mem (hlev σ h)).2
  have hv3 : ∀ σ < s₁, s₀ + (v σ : ℝ)/(1 - v σ) = e.A (T σ) := fun σ h => by
    rw [hv1 σ h, usr_inv (hlev σ h)]; ring
  -- the components
  have mA : ∀ σ < s₁, ∀ p ∈ half, ∀ w, f p = pt w → (p ∈ Sv (Past A σ) (pt y) ↔ w ∈ rm c u (T σ)) := fun σ h p hp w hw' =>
    sv_disk K₀ hu hw hy (hg1 σ h) (H.self (hTu σ h)) hp hw'
  have mB : ∀ σ < s₁, ∀ p ∈ half, ∀ w, f p = pt w → (p ∈ Sv (Past b (E (v σ))) (pt y) ↔ w ∈ rm c u (T σ)) := fun σ h p hp w hw' => by
    rw [sv_branch hy.1 H M hg hE (hv2 σ h) hp hw', hv3 σ h]
    exact H.dom _ (hTu σ h) w
  have sA : ∀ σ < s₁, Sv (Past A σ) (pt y) ⊆ half := fun σ h p hp =>
    ((exists_cell (isClosed_past A σ) (subset_closure hyh) (fun ⟨t, ht, e⟩ => hx2 t ht.1 (ht.2.trans_lt h) e)).sub hp).1
  have hE1 : ((E 1 : I) : ℝ) = 1 := by rw [show E 1 = 1 from E.map_top]; rfl
  have hE0 : ((E 0 : I) : ℝ) = 0 := by rw [show E 0 = 0 from E.map_bot]; rfl
  have hEl : ∀ a b : I, a < b → ((E a : I) : ℝ) < E b := fun a b h => E.strictMono h
  have sB : ∀ σ < s₁, Sv (Past b (E (v σ))) (pt y) ⊆ half := fun σ h p hp => by
    refine ((exists_cell (isClosed_past b _) (subset_closure hyh) (fun ⟨t, ht, e⟩ => ?_)).sub hp).1
    have h3 := hEnd.2 t ⟨ht.1, ht.2.trans (E _).2.2⟩ e
    have h4 := hEl (v σ) 1 (hv2 σ h)
    rw [hE1] at h4
    exact absurd ht.2 (by rw [h3]; exact not_le.2 h4)
  have hfin : ∀ p ∈ half, ∃ w ∈ rm c u (c.through z), f p = pt w := fun p hp => by
    obtain ⟨w, h3, h4⟩ := hu.2.2.1.mapsTo hp
    exact ⟨w, hw ▸ h3, h4.symm⟩
  have hfs : ∀ w ∈ rm c u (c.through z), ∃ p ∈ half, f p = pt w := fun w h => hu.2.2.1.surjOn ⟨w, hw.symm ▸ h, rfl⟩
  have rmA : ∀ σ < s₁, ∀ σ' < s₁, Sv (Past A σ) (pt y) = Sv (Past A σ') (pt y) ↔ rm c u (T σ) = rm c u (T σ') := by
    intro σ h σ' h'
    constructor
    · intro e
      ext w
      constructor
      · intro hw'
        obtain ⟨p, hp, h3⟩ := hfs w (rm_anti u (hT0 σ h) hw')
        exact (mA σ' h' p hp w h3).1 (e ▸ (mA σ h p hp w h3).2 hw')
      · intro hw'
        obtain ⟨p, hp, h3⟩ := hfs w (rm_anti u (hT0 σ' h') hw')
        exact (mA σ h p hp w h3).1 (e ▸ (mA σ' h' p hp w h3).2 hw')
    · intro e
      ext p
      constructor
      · intro hp
        obtain ⟨w, -, h3⟩ := hfin p (sA σ h hp)
        exact (mA σ' h' p (sA σ h hp) w h3).2 (e ▸ (mA σ h p (sA σ h hp) w h3).1 hp)
      · intro hp
        obtain ⟨w, -, h3⟩ := hfin p (sA σ' h' hp)
        exact (mA σ h p (sA σ' h' hp) w h3).2 (e ▸ (mA σ' h' p (sA σ' h' hp) w h3).1 hp)
  have rmL : ∀ t < c.through u, ∀ t' < c.through u, e.A t = e.A t' ↔ rm c u t = rm c u t' := by
    intro t h t' h'
    refine ⟨fun e1 => ?_, fun e1 => ?_⟩
    · ext w
      rw [← H.dom t h, ← H.dom t' h', e1]
    · by_contra hn
      exact H.lvl_ne h h' hn e1
  -- the clock
  set Q : ℝ → ℝ := fun s => if s < s₁ then ((E (v (pI s)) : I) : ℝ) else 1 with hQ
  have Q1 : ∀ s < (s₁:ℝ), Q s = E (v (pI s)) := fun s h => ite_eq_left h
  have Q2 : Q s₁ = 1 := ite_eq_right (lt_irrefl _)
  have pl : ∀ s ∈ Ico 0 (s₁:ℝ), pI s < s₁ ∧ ((pI s : I) : ℝ) = s := fun s hs => by
    have h3 : s ∈ I := ⟨hs.1, hs.2.le.trans s₁.2.2⟩
    rw [show pI s = ⟨s, h3⟩ from projIcc_of_mem _ h3]; exact ⟨hs.2, rfl⟩
  have vm : ∀ σ σ', σ ≤ σ' → σ' < s₁ → v σ ≤ v σ' := fun σ σ' h h' => by
    have h3 := H.mono (hTu σ (h.trans_lt h')) (hTu σ' h') (hTm σ σ' h h')
    show (v σ : ℝ) ≤ v σ'
    rw [hv1 σ (h.trans_lt h'), hv1 σ' h']
    rcases h3.lt_or_eq with h4 | h4
    · exact (usr_lt (hlev σ (h.trans_lt h')) (by linarith)).le
    · rw [h4]
  have vi : ∀ σ < s₁, ∀ σ' < s₁, v σ = v σ' ↔ e.A (T σ) = e.A (T σ') := fun σ h σ' h' => by
    refine ⟨fun e1 => ?_, fun e1 => ?_⟩
    · rw [← hv3 σ h, ← hv3 σ' h', e1]
    · show pI _ = pI _
      rw [e1]
  have Qm : MonotoneOn Q (Icc 0 (s₁:ℝ)) := by
    intro a ha b' hb' hab
    rcases hb'.2.lt_or_eq with h3 | h3
    · have pa := pl a ⟨ha.1, hab.trans_lt h3⟩
      have pb := pl b' ⟨hb'.1, h3⟩
      rw [Q1 a (hab.trans_lt h3), Q1 b' h3]
      exact E.monotone (vm _ _ (show ((pI a : I):ℝ) ≤ (pI b' : I) by rw [pa.2, pb.2]; exact hab) pb.1)
    · rw [h3, Q2]
      show (if a < s₁ then ((E (v (pI a)) : I) : ℝ) else 1) ≤ 1
      split_ifs
      · exact (E _).2.2
      · exact le_rfl
  have cγ : Continuous fun s : ℝ => (γ (pI s) : ℝ) := continuous_subtype_val.comp (K₀.cont.comp continuous_projIcc)
  have cT : ∀ s : ℝ, (γ (pI s) : ℝ) < 1 → ContinuousAt (fun s => T (pI s)) s := fun s h =>
    continuousAt_const.add (cγ.continuousAt.div (continuousAt_const.sub cγ.continuousAt) (by linarith))
  have cE : Continuous fun x : ℝ => ((E (pI x) : I) : ℝ) := continuous_subtype_val.comp (E.continuous.comp continuous_projIcc)
  have pe : pI (s₁:ℝ) = s₁ := projIcc_val _ s₁
  have t1 : Tendsto (fun s => e.A (T (pI s)) - s₀) (𝓝[<] (s₁:ℝ)) atTop := by
    refine tendsto_atTop.2 fun M' => ?_
    obtain ⟨t, h3, h4⟩ := H.onto (M' + s₀)
    have h5 : ContinuousAt (fun s => T (pI s)) s₁ := cT _ (by rw [pe]; exact hum.2)
    have h6 : ∀ᶠ s in 𝓝 (s₁:ℝ), t < T (pI s) := h5.eventually (lt_mem_nhds (by
      show t < T (pI s₁)
      rw [pe, show T s₁ = c.through u from hum.1]; exact h3))
    filter_upwards [nhdsWithin_le_nhds h6, nhdsWithin_le_nhds (lt_mem_nhds hs0), self_mem_nhdsWithin] with s h7 h8 h9
    have h10 := H.mono h3 (hTu _ (pl s ⟨h8.le, h9⟩).1) h7.le
    linarith
  have t2 : Tendsto (fun s => ((E (pI (usr s)) : I) : ℝ)) atTop (𝓝 1) := by
    have h3 := (cE.tendsto 1).comp usr_tend
    rwa [show pI 1 = 1 from projIcc_right _, hE1] at h3
  have Qc : ContinuousOn Q (Icc 0 (s₁:ℝ)) := by
    intro s hs
    rcases hs.2.lt_or_eq with h3 | h3
    · have hs' : s ∈ Ico 0 (s₁:ℝ) := ⟨hs.1, h3⟩
      have p1 := (pl s hs').1
      have c1 : ContinuousAt e.A (T (pI s)) := H.cont.continuousAt (Iio_mem_nhds (hTu _ p1))
      have c2 : ContinuousAt (fun s => e.A (T (pI s)) - s₀) s :=
        (ContinuousAt.comp (f := fun s => T (pI s)) c1 (cT s (hg1 _ p1))).sub continuousAt_const
      have c3 : ContinuousAt (fun s => usr (e.A (T (pI s)) - s₀)) s :=
        ContinuousAt.comp (g := usr) (f := fun s => e.A (T (pI s)) - s₀) (usr_cont (hlev _ p1)) c2
      have c4 : ContinuousAt (fun s => ((E (v (pI s)) : I) : ℝ)) s := cE.continuousAt.comp c3
      refine (c4.congr ?_).continuousWithinAt
      filter_upwards [Iio_mem_nhds h3] with a ha using (Q1 a ha).symm
    · subst h3
      have hsub : Icc 0 (s₁:ℝ) ⊆ Iic (s₁:ℝ) := fun x hx => hx.2
      refine ContinuousWithinAt.mono ?_ hsub
      rw [← continuousWithinAt_Iio_iff_Iic]
      show Tendsto Q (𝓝[<] (s₁:ℝ)) (𝓝 (Q s₁))
      rw [Q2]
      refine (t2.comp t1).congr' ?_
      exact eventually_nhdsWithin_of_forall fun a ha => (Q1 a ha).symm
  have p0 : (0:I) < s₁ := hs0
  have z0 : e.A (T 0) = s₀ := by
    by_contra hn
    have h4 : c.through z < T 0 := lt_of_le_of_ne (hT0 0 p0) fun e1 => hn (by rw [← e1])
    obtain ⟨t, h6, h7, h8⟩ := rm_enter h4 (rm_sub u _ (H.self (hTu 0 p0))) (H.lvl_ne (hTu 0 p0) hi hn)
    have h9 := usr_mem (sub_pos.2 h6).le
    have h10 : fw c z (usr (t - c.through z)) = pt (c.η t) := fw_usr h6.le
    have h10' : pt (c.η t) ∈ vis l z := ⟨_, hw.symm ▸ h8, rfl⟩
    obtain ⟨σ, h11⟩ := K₀.ran ⟨_, h9.1⟩ (by show fw c z (usr (t - c.through z)) ∈ _; rw [h10]; exact h10')
    have h12 : σ ≤ 0 := K₀.mono.le_iff_le.1 (by
      rw [h11]
      show usr (t - c.through z) ≤ γ 0
      have h13 : t - c.through z ≤ (γ 0 : ℝ)/(1-γ 0) := sub_le_iff_le_add'.2 h7
      rcases h13.lt_or_eq with h14 | h14
      · rw [← inv_usr (hg1 0 p0)]; exact (usr_lt (sub_pos.2 h6).le h14).le
      · rw [h14, inv_usr (hg1 0 p0)])
    have h13 : σ = 0 := le_antisymm h12 bot_le
    subst h13
    have h14 : f (A.run ((0:I):ℝ)) = pt (c.η t) := by
      rw [K₀.eq 0, h11]; exact h10
    have h15 := K₀.bd _ (K₀.run_mem 0) (h14 ▸ h10')
    have h16 : A.run ((0:I):ℝ) = pt 0 := K₀.start
    rw [show (tvl c q i l).run ((0:I):ℝ) = pt 0 from h16] at h15
    have h17 : (0:ℝ) < (0:ℂ).im := half_mem.1 h15
    simp at h17
  have Q0 : Q 0 = 0 := by
    rw [Q1 0 hs0, show pI 0 = 0 from projIcc_left _]
    have : v 0 = 0 := by
      show pI (usr (e.A (T 0) - s₀)) = 0
      rw [z0, sub_self, show usr 0 = 0 by simp [usr]]; exact projIcc_left _
    rw [this, hE0]
  have Ql : ∀ t ∈ Ico 0 (s₁:ℝ), Q t < 1 := fun t ht => by
    rw [Q1 t ht.2, ← hE1]
    exact hEl _ _ (hv2 _ (pl t ht).1)
  have Qp : ∀ t ∈ Ioc 0 (s₁:ℝ), 0 < Q t := fun t ht => by
    rcases ht.2.lt_or_eq with h3 | h3
    swap
    · rw [h3, Q2]; exact one_pos
    obtain ⟨p1, p2⟩ := pl t ⟨ht.1.le, h3⟩
    obtain ⟨σ, h4, h5, h6⟩ := K₀.dns (show (0:I) < pI t by show (0:ℝ) < (pI t : I); rw [p2]; exact ht.1)
    obtain ⟨w, h7, h8⟩ := hfin _ h6
    have h9 : w = c.η (T σ) := OnePoint.coe_injective (h8.symm.trans ((K₀.eq σ).trans (fw_tm (hg1 σ (h5.trans p1)))))
    have h10 : e.A (T (pI t)) ≠ s₀ := fun e1 => by
      have h11 := (rmL _ (hTu _ p1) _ hi).1 e1
      rw [← h11] at h7
      exact rm_sub u _ h7 ⟨T σ, hTm _ _ h5.le p1, h9.symm⟩
    have h11 : 0 < e.A (T (pI t)) - s₀ := lt_of_le_of_ne (hlev _ p1) fun e1 => h10 (by linarith)
    rw [Q1 t h3, ← hE0]
    refine hEl _ _ ?_
    show (0:ℝ) < v (pI t)
    rw [hv1 _ p1]
    have := usr_lt le_rfl h11
    rwa [show usr 0 = 0 by simp [usr]] at this
  have hP : Prj A b (pt y) s₁ Q := by
    refine prj_of_sv (subset_closure hyh) hs0 s₁.2.2 hx1 hx2 hEnd.1 (fun t h3 h4 e1 => h4.ne (hEnd.2 t ⟨h3, h4.le⟩ e1)) Qm Qc Q0 Q2 Ql Qp
      (fun t ht => ?_) fun t ht t' ht' => ?_
    · obtain ⟨p1, p2⟩ := pl t ht
      rw [Q1 t ht.2]
      have e1 : Past A t = Past A (pI t : I) := by rw [p2]
      rw [e1]
      ext p
      constructor
      · intro hp
        obtain ⟨w, -, h3⟩ := hfin p (sA _ p1 hp)
        exact (mB _ p1 p (sA _ p1 hp) w h3).2 ((mA _ p1 p (sA _ p1 hp) w h3).1 hp)
      · intro hp
        obtain ⟨w, -, h3⟩ := hfin p (sB _ p1 hp)
        exact (mA _ p1 p (sB _ p1 hp) w h3).2 ((mB _ p1 p (sB _ p1 hp) w h3).1 hp)
    · obtain ⟨p1, p2⟩ := pl t ht
      obtain ⟨p1', p2'⟩ := pl t' ht'
      have e1 : Past A t = Past A (pI t : I) := by rw [p2]
      have e2 : Past A t' = Past A (pI t' : I) := by rw [p2']
      rw [Q1 t ht.2, Q1 t' ht'.2, e1, e2, rmA _ p1 _ p1', ← rmL _ (hTu _ p1) _ (hTu _ p1'), ← vi _ p1 _ p1']
      exact ⟨fun h => E.injective (Subtype.ext h), fun h => by rw [h]⟩
  have hxA : pt y ∈ A.trace := by rw [show A.trace = closure half from K₀.trace]; exact subset_closure hyh
  have hxs : pt y ≠ A.start := by rw [show A.start = pt 0 from K₀.start]; exact hne0
  have hft : A.firstTime {pt y} = s₁ := by
    obtain ⟨-, h3, h4, -⟩ := first_facts hxA hxs
    have : A.firstTime {pt y} ∈ A.times (pt y) := ⟨h3, h4⟩
    rwa [show A.times (pt y) = {(s₁:ℝ)} from h1] at this
  exact (projects_iff hxA hxs).2 ⟨Q, hft ▸ hP⟩

end IGBlueprint.Lib.N36_2Fin
