import IGBlueprint.Lib.N56_2FinSde

/-!
# Node 56.2: step 5, second part: the open half and its access

`side_img`: the sides of a translated wall. `Late.wall`: the clauses of `pastWall` for one wall, from the disk map of the past and the access along
half disks. `wallStep`: step 5, for the upper wall if the sheets come upwards, and for the lower wall if they come downwards.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet ProperLine SidePair)
open IGBlueprint.Lib.N29_5Fin (exp_eq_deck deck_ne)
open IGBlueprint.Lib.N55_1Fin (Bd deck_deck low_mono upp_anti side1)

variable {a c w : Passage} {X : Curve} {z : ℂ}

theorem side_img {f : ℝ → ℂ} (hf : ProperLine f) (i : ℤ) : deck i '' upSet f = upSet (deck i ∘ f) ∧ deck i '' downSet f = downSet (deck i ∘ f) := by
  constructor <;> ext v <;> rw [deck_neg_iff]
  · have := (N29_5Fin.side_deck hf 0 i (deck (-i) v)).1
    rw [deck_back, zero_add, N55_1Fin.deck0f] at this; exact this.symm
  · have := (N29_5Fin.side_deck hf 0 i (deck (-i) v)).2
    rw [deck_back, zero_add, N55_1Fin.deck0f] at this; exact this.symm

theorem side_pair {f : ℝ → ℂ} (hf : ProperLine f) (i : ℤ) {S S' : Set ℂ} (h : SidePair f S S') : SidePair (deck i ∘ f) (deck i '' S) (deck i '' S') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl (side_img hf i)
  · exact .inr ⟨(side_img hf i).2, (side_img hf i).1⟩

/-- The exponential map is injective on a disk of radius one, with a continuous inverse. -/
theorem log_back {v : ℂ} (hv : v ∈ ball z 1) : z + Complex.log (Complex.exp v * Complex.exp (-z)) = v := by
  have h1 : |(v - z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact hv)
  rw [abs_lt] at h1
  have hπ := Real.pi_gt_three
  rw [← Complex.exp_add, ← sub_eq_add_neg, Complex.log_exp (by linarith) (by linarith)]; ring

theorem back_cont (z : ℂ) : ContinuousAt (fun y : Sph => z + Complex.log (value y * Complex.exp (-z))) (pt (Complex.exp z)) := by
  have h1 : value (pt (Complex.exp z)) * Complex.exp (-z) = 1 := by
    show Complex.exp z * _ = 1; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine continuousAt_const.add (ContinuousAt.clog ((WindSwap.continuousAt_value (OnePoint.coe_ne_infty _)).mul continuousAt_const) ?_)
  rw [h1]; exact Complex.one_mem_slitPlane

/-- **The wall between two visits.** -/
theorem Late.wall {sd : Set ℂ} {i j : ℤ} {t : ℝ} {later : ℤ → Prop} (Q : Late a c X z w sd i t later) (D : Dat a c X) (O : Ord a c X z)
    (h2 : DiskStep) (h3 : AccessStep) (hj : j ∈ Sh a c z) (hjt : t < Tm X z j) (up : Bool)
    (hup : (if up then w.above else w.below) = sd) : pastWall X z w i up t := by
  obtain ⟨sd', hS⟩ := Q.side
  have hd := N77_2Fin.proper_deck Q.line i
  have hL : deck i '' range w.pos = range (deck i ∘ w.pos) := (range_comp _ _).symm
  have hz : z ∈ deck i '' range w.pos := deck_neg_iff.2 Q.mem
  obtain ⟨F, F0, FL, FS⟩ := exists_flat hd (side_pair Q.line i hS) (hL ▸ hz)
  have F0' : F.symm 0 = z := by rw [← F0, F.symm_apply_apply]
  -- the size of the chart
  have hev : ∀ᶠ y in 𝓝 (0:ℂ), F.symm y ∈ ball z 1 ∧ (F.symm y ∈ deck i '' range w.pos → F.symm y ∈ deck i '' (X.part 0 t).onLog) ∧
      (deck (-i) (F.symm y) ∈ sd → pt (Complex.exp (F.symm y)) ∉ Yp X '' Icc 0 t) := by
    have : Tendsto F.symm (𝓝 0) (𝓝 z) := by have := F.symm.continuous.tendsto 0; rwa [F0'] at this
    exact this.eventually ((show ∀ᶠ v in 𝓝 z, v ∈ ball z 1 from ball_mem_nhds z one_pos).and ((Q.trc O).and (Q.free D O)))
  obtain ⟨ε, hε, hN⟩ := Metric.eventually_nhds_iff.1 hev
  set S := deck i '' sd with hSd
  set N := F ⁻¹' ball (0:ℂ) ε with hNd
  have hNp : ∀ v ∈ N, v ∈ ball z 1 ∧ (v ∈ deck i '' range w.pos → v ∈ deck i '' (X.part 0 t).onLog) ∧
      (deck (-i) v ∈ sd → pt (Complex.exp v) ∉ Yp X '' Icc 0 t) := fun v hv => by
    have := hN (y := F v) hv; rwa [F.symm_apply_apply] at this
  have hNz : N ∈ 𝓝 z := F.continuous.continuousAt.preimage_mem_nhds (by rw [F0]; exact ball_mem_nhds _ hε)
  set G : Region := (pt ∘ Complex.exp) '' (S ∩ N) with hG
  set x := pt (Complex.exp z) with hx
  have hinj : InjOn Complex.exp N := fun v hv v' hv' e => by
    rw [← log_back (hNp v hv).1, e, log_back (hNp v' hv').1]
  have hoft : ∀ s ∈ Ioc t 1, Yp X s = x → s ∈ closure {q ∈ Ioc t 1 | Yp X q ∈ G} := fun s hs e => Q.often D O hNz hs e
  -- the half disk
  set φ : ℂ → Sph := fun y => pt (Complex.exp (F.symm y)) with hφ
  have φc : Continuous φ := OnePoint.continuous_coe.comp (Complex.continuous_exp.comp F.symm.continuous)
  have φ0 : φ 0 = x := by rw [hφ]; beta_reduce; rw [F0']
  have φG : φ '' (H ∩ ball 0 ε) = G := by
    ext y
    constructor
    · rintro ⟨r, ⟨h4, h5⟩, rfl⟩
      exact ⟨F.symm r, ⟨(FS _).2 (by rwa [F.apply_symm_apply]), by rw [hNd, mem_preimage, F.apply_symm_apply]; exact h5⟩, rfl⟩
    · rintro ⟨v, ⟨h4, h5⟩, rfl⟩
      exact ⟨F v, ⟨(FS _).1 h4, h5⟩, by rw [hφ]; beta_reduce; rw [F.symm_apply_apply]; rfl⟩
  have hGc : IsPreconnected G := φG ▸ ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected.image φ φc.continuousOn
  set P := Yp X '' Icc 0 t with hP
  have hGP : G ⊆ Pᶜ := by
    rintro _ ⟨v, ⟨h4, h5⟩, rfl⟩
    exact (hNp v h5).2.2 (deck_neg_iff.1 h4)
  have hPc : IsClosed P := by rw [hP, past_eq D.ends Q.time]; exact (N45_1Fin.spast_compact D.val _).isClosed
  obtain ⟨f, u, hf, hf0, uc, um, uv⟩ := h2 X D.ends D.val t Q.time
  have hU0 : pt 0 ∈ Pᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, hf.1.2.1.2.nonempty.some_mem⟩
  have hUP : zeroComponent P ⊆ Pᶜ := connectedComponentIn_subset _ _
  have hUcl : ∀ y ∈ closure (zeroComponent P), y ∉ P → y ∈ zeroComponent P := fun y hy hn => by
    by_contra h
    have h4 : y ∈ frontier (zeroComponent P) := by
      rw [show frontier (zeroComponent P) = closure (zeroComponent P) \ zeroComponent P from hf.1.2.1.1.frontier_eq]; exact ⟨hy, h⟩
    exact hn (SphereTopology.frontier_subset_of_isComp_compl hPc ⟨pt 0, hU0, rfl⟩ h4)
  have hfut : ∀ q ∈ Ioc t 1, Yp X q ∈ G → Yp X q ∈ zeroComponent P := fun q hq h =>
    hUcl _ (uv q ⟨hq.1.le, hq.2⟩ ▸ ArcNonconstancy.mapsTo_closure hf (um ⟨hq.1.le, hq.2⟩)) (hGP h)
  -- a later visit
  have hTj : Tm X z j ∈ unitInterval ∧ Yp X (Tm X z j) = x := by
    have : Tm X z j ∈ {q ∈ unitInterval | Yp X q = pt (Complex.exp z)} := O.img ▸ mem_image_of_mem _ hj
    exact this
  have hGU : G ⊆ zeroComponent P := by
    obtain ⟨q, hq, h4⟩ := closure_nonempty_iff.1 ⟨_, hoft _ ⟨hjt, hTj.1.2⟩ hTj.2⟩
    have h5 := hfut q hq h4
    have h6 := hGc.subset_connectedComponentIn h4 hGP
    have h7 : zeroComponent P = connectedComponentIn Pᶜ (Yp X q) := connectedComponentIn_eq h5
    rw [h7]; exact h6
  have hxP : x ∈ P := by
    have h4 : Tm X z i ∈ {q ∈ unitInterval | Yp X q = pt (Complex.exp z)} := O.img ▸ mem_image_of_mem _ Q.sheet
    exact ⟨_, ⟨h4.1.1, Q.old.le⟩, h4.2⟩
  have φx : Tendsto φ (𝓝[H] 0) (𝓝 x) := by rw [← φ0]; exact (φc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hH0 : (𝓝[H] (0:ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    show (0:ℂ) ∈ closure {y : ℂ | 0 < y.im}
    rw [Complex.closure_setOfPred_lt_im]; exact le_refl (0:ℝ)
  have hin : ∀ᶠ y in 𝓝[H] (0:ℂ), y ∈ H ∩ ball 0 ε := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε))
  obtain ⟨v, hv, fv, hlim⟩ := h3 f _ x φ ε hε hf φc.continuousOn (fun y hy => hGU (φG ▸ mem_image_of_mem φ hy)) φx fun h => hUP h hxP
  -- from the half disk to its image
  have hback : ∀ y ∈ H ∩ ball (0:ℂ) ε, F (z + Complex.log (value (φ y) * Complex.exp (-z))) = y := fun y hy => by
    have h4 : F.symm y ∈ ball z 1 := (hN (y := y) hy.2).1
    show F (z + Complex.log (Complex.exp (F.symm y) * Complex.exp (-z))) = y
    rw [log_back h4, F.apply_symm_apply]
  have hκ : Tendsto (fun y : Sph => F (z + Complex.log (value y * Complex.exp (-z)))) (𝓝[G] x) (𝓝[H] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : F (z + Complex.log (value x * Complex.exp (-z))) = 0 := by
        show F (z + Complex.log (Complex.exp z * Complex.exp (-z))) = 0
        rw [log_back (mem_ball_self one_pos), F0]
      have h5 := (F.continuous.continuousAt.comp (back_cont z)).tendsto
      rw [Function.comp_apply, h4] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [← φG] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      rw [hback r hr]; exact hr.1
  have hlimG : Tendsto (InverseOn f disc) (𝓝[G] x) (𝓝 v) := by
    refine (hlim.comp hκ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [← φG] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    show InverseOn f disc (φ (F _)) = _
    rw [hback r hr]
  refine ⟨hz, F, F0, by rw [hL]; exact FL, ?_, ε, hε, hinj, ?_, ?_, by rw [hup]; exact hoft⟩
  · rw [hup]
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩; exact (FS r).1 hr
    · intro hy; exact ⟨F.symm y, (FS _).2 (by rwa [F.apply_symm_apply]), F.apply_symm_apply y⟩
  · rintro y ⟨h4, h5⟩; exact (hNp y h5).2.1 h4
  · rw [hup]
    refine ⟨hGU, mem_closure_of_tendsto φx (hin.mono fun y hy => (φG.subset (mem_image_of_mem φ hy) : φ y ∈ G)), f, hf, hf0, v, hv, fv, hlimG, u, uc, um, uv,
      fun s hs e => ?_⟩
    -- the later visits
    have hs' : s ∈ Icc t 1 := ⟨hs.1.le, hs.2⟩
    set E := {q ∈ Ioc t 1 | Yp X q ∈ G} with hE
    have hEI : E ⊆ Icc t 1 := fun q hq => ⟨hq.1.1.le, hq.1.2⟩
    have hne : (𝓝[E] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hoft s hs e)
    have hY : ContinuousOn (Yp X) (Icc t 1) := (hf.2.comp uc um).congr fun q hq => (uv q hq).symm
    have h5 := (hY s hs').tendsto
    rw [show Yp X s = x from e] at h5
    have h6 : Tendsto (Yp X) (𝓝[E] s) (𝓝[G] x) := tendsto_nhdsWithin_iff.2
      ⟨h5.mono_left (nhdsWithin_mono _ hEI), eventually_mem_nhdsWithin.mono fun q hq => hq.2⟩
    refine tendsto_nhds_unique ((uc s hs').tendsto.mono_left (nhdsWithin_mono _ hEI)) ((hlimG.comp h6).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with q hq
    have h7 := hGU hq.2
    have h8 := inv_mem hf h7
    exact hf.1.2.2.1.injOn h8.1 (disc_of hf (um (hEI hq)) (by rw [uv q (hEI hq)]; exact h7)) (h8.2.trans (uv q (hEI hq)).symm)

/-- **Step 5.** -/
theorem wallStep : WallStep := by
  intro h2 h3 a c X z D hI O i hi j hj hij t ht
  have S := D.str
  have hTI : ∀ k ∈ Sh a c z, Tm X z k ∈ unitInterval := fun k hk => (O.img ▸ mem_image_of_mem _ hk : Tm X z k ∈ {q ∈ unitInterval | _}).1
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨(hTI i hi).1.trans_lt ht.1, ht.2.trans_le (hTI j hj).2⟩
  have hlt := ht.1.trans ht.2
  rcases lt_or_ge i j with h | h
  · obtain rfl : j = i + 1 := by rw [abs_of_pos (sub_pos.2 h)] at hij; omega
    have hm : StrictMonoOn (Tm X z) (Sh a c z) := O.mono.resolve_right fun h4 => absurd (h4 hi hj h) hlt.not_gt
    obtain ⟨-, s, q⟩ := two_at S hi hj
    have Q : Late a c X z c (upSet c.pos) i t (fun k => i < k) := by
      refine ⟨S.lc, ⟨_, .inl ⟨rfl, rfl⟩⟩, ⟨s, q⟩, D.bkc, hi, ht', ht.1, fun k v h4 h5 => ?_, fun k v h4 h5 => ?_, fun k hk h4 => ?_, fun k hk h4 => ?_⟩
      · by_contra h6
        exact upp_anti S v (show -i ≤ -k by omega) h5.2 h4
      · by_contra h6
        exact upp_anti S v (show -k + 1 ≤ -i by omega) h6 (S.h2.2 ((side1 S.la (-k) v).1.2 h5.1))
      · exact ht.2.trans_le (hm.monotoneOn hj hk (by omega))
      · exact (hm.lt_iff_lt hi hk).1 (ht.1.trans h4)
    rw [ite_eq_left h, decide_eq_true h]
    exact Q.wall D O h2 h3 hj ht.2 true rfl
  · have h : j < i := lt_of_le_of_ne h fun h => hlt.ne (by rw [h])
    obtain rfl : i = j + 1 := by rw [abs_of_neg (sub_neg.2 h)] at hij; omega
    have hm : StrictAntiOn (Tm X z) (Sh a c z) := O.mono.resolve_left fun h4 => absurd (h4 hj hi h) hlt.not_gt
    obtain ⟨⟨s, q⟩, -⟩ := two_at S hj hi
    have Q : Late a c X z a (downSet a.pos) (j + 1) t (fun k => k < j + 1) := by
      refine ⟨S.la, ⟨_, .inr ⟨rfl, rfl⟩⟩, ⟨s, q⟩, D.bka, hi, ht', ht.1, fun k v h4 h5 => ?_, fun k v h4 h5 => ?_, fun k hk h4 => ?_, fun k hk h4 => ?_⟩
      · by_contra h6
        exact low_mono S v (show -k ≤ -(j + 1) by omega) h5.1 h4
      · by_contra h6
        refine low_mono S v (show -(j + 1) ≤ -k - 1 by omega) h6 ((side1 S.la (-k - 1) v).2.1 ?_)
        rw [sub_add_cancel]; exact S.h2.1 h5.2
      · exact ht.2.trans_le (hm.antitoneOn hk hj (by omega))
      · exact (hm.lt_iff_gt hi hk).1 (ht.1.trans h4)
    rw [ite_eq_right (not_lt.2 h.le), decide_eq_false (not_lt.2 h.le)]
    exact Q.wall D O h2 h3 hj ht.2 false rfl

end IGBlueprint.Lib.N56_2Fin
