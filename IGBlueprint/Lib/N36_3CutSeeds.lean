import IGBlueprint.Lib.N36_3CutPhi
import IGBlueprint.Lib.N36_3CutMatch
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N36_3BranchMeas
import IGBlueprint.Lib.RadSewC

/-!
# Node 36.3: the new probes after a cut

The new seeds are the images of the old probes which are still in the domain at the cut time, in the
order of their indices. They are read from the record of the stopped branch, measurably.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N33_1Fin
open InteractingSLE.Sec2.Assembly (PCode enc)

/-- The record of the stopped branch at the cut. -/
abbrev CutRec : Type := ℝ≥0 × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞) × CircleWord

/-- The data at which the disk map is read for the point `a`. -/
def flowAt (a : ℂ) (e : CutRec) : DiskFlowInput := (enc e.2.1.1, e.1, a)

/-- Probe `m` is still in the domain at the cut. -/
def survives (a : ℕ → ℂ) (e : CutRec) (m : ℕ) : Prop :=
  a m ∈ radialDomain (decodeAngle (enc e.2.1.1)) e.1

/-- The image of the probe `a m` in the chart of the new branch. -/
def newSeed (b : ℝ) (a : ℕ → ℂ) (e : CutRec) (m : ℕ) : ℂ :=
  dh (cis (b/2)) (cis (b - decodeAngle (enc e.2.1.1) e.1) * diskMapRead (flowAt (a m) e))

/-- The new seeds. -/
def newSeeds (b : ℝ) (a : ℕ → ℂ) (e : CutRec) : SeedList :=
  fun q => newSeed b a e (Nat.nth (survives a e) q)

private theorem measurable_drive : Measurable fun e : CutRec => enc e.2.1.1 :=
  measurable_enc.comp (measurable_fst.comp (measurable_fst.comp measurable_snd))

private theorem measurable_flowAt (a : ℂ) : Measurable (flowAt a) :=
  measurable_drive.prodMk (measurable_fst.prodMk measurable_const)

private theorem measurableSet_survives (a : ℕ → ℂ) (m : ℕ) :
    MeasurableSet {e : CutRec | survives a e m} :=
  measurable_flowAt (a m) measurableSet_diskSurvives

private theorem measurable_newSeed (b : ℝ) (a : ℕ → ℂ) (m : ℕ) :
    Measurable fun e => newSeed b a e m := by
  have h1 : Measurable fun e : CutRec => decodeAngle (enc e.2.1.1) e.1 :=
    measurable_decodeAngle_eval.comp (measurable_drive.prodMk measurable_fst)
  have h2 : Measurable fun e : CutRec => diskMapRead (flowAt (a m) e) :=
    measurable_diskMapRead.comp (measurable_flowAt _)
  have h3 : Measurable (dh (cis (b/2))) := by
    unfold dh
    fun_prop
  have h4 : Measurable fun e : CutRec => cis (b - decodeAngle (enc e.2.1.1) e.1) := by
    unfold cis
    fun_prop
  exact h3.comp (h4.mul h2)

private theorem measurable_count (a : ℕ → ℂ) (m : ℕ) :
    Measurable fun e : CutRec => Nat.count (survives a e) m := by
  simp only [Nat.count_eq_card_filter_range, Finset.card_filter]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_survives a i) measurable_const measurable_const

private theorem measurable_nth (a : ℕ → ℂ) (q : ℕ) :
    Measurable fun e : CutRec => Nat.nth (survives a e) q := by
  have h0 (m : ℕ) (hm : m ≠ 0) : MeasurableSet {e : CutRec | Nat.nth (survives a e) q = m} := by
    have e1 : {e : CutRec | Nat.nth (survives a e) q = m} =
        {e | survives a e m} ∩ {e | Nat.count (survives a e) m = q} := by
      ext e
      simp only [mem_setOf_eq, mem_inter_iff]
      constructor
      · intro h
        have hcard : ∀ hf : (setOf (survives a e)).Finite, q < hf.toFinset.card := by
          intro hf
          by_contra hc
          exact hm (h ▸ Nat.nth_of_card_le hf (not_lt.1 hc))
        exact ⟨h ▸ Nat.nth_mem q hcard, h ▸ Nat.count_nth hcard⟩
      · rintro ⟨h1, h2⟩
        rw [← h2]
        exact Nat.nth_count h1
    rw [e1]
    exact (measurableSet_survives a m).inter (measurable_count a m (measurableSet_singleton q))
  refine measurable_to_countable' fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have e1 : (fun e : CutRec => Nat.nth (survives a e) q) ⁻¹' {0} =
        (⋃ k, ⋃ _ : k ≠ 0, {e : CutRec | Nat.nth (survives a e) q = k})ᶜ := by
      ext e
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_setOf_eq,
        exists_prop, not_exists, not_and]
      exact ⟨fun h k hk h' => hk (h'.symm.trans h), fun h => by_contra fun h' => h _ h' rfl⟩
    rw [e1]
    exact (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun hk => h0 k hk).compl
  · exact h0 m hm

private theorem measurable_select {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (F : α → ℕ → β) (hF : ∀ m, Measurable fun e => F e m) (n : α → ℕ) (hn : Measurable n) :
    Measurable fun e => F e (n e) := by
  have h : Measurable fun p : α × ℕ => F p.1 p.2 :=
    measurable_from_prod_countable_left (f := fun p : α × ℕ => F p.1 p.2) hF
  exact h.comp (measurable_id.prodMk hn)

theorem measurable_newSeeds (b : ℝ) (a : ℕ → ℂ) : Measurable (newSeeds b a) :=
  Measurable.of_eval fun q => measurable_select (fun e m => newSeed b a e m)
    (fun m => measurable_newSeed b a m) (fun e => Nat.nth (survives a e) q) (measurable_nth a q)

/-- The new seeds are measurable also when the gap depends on the record. -/
theorem measurable_newSeeds_var {B : CutRec → ℝ} (hB : Measurable B) (a : ℕ → ℂ) :
    Measurable fun e => newSeeds (B e) a e := by
  have hs (m : ℕ) : Measurable fun e : CutRec => newSeed (B e) a e m := by
    have h1 : Measurable fun e : CutRec => decodeAngle (enc e.2.1.1) e.1 :=
      measurable_decodeAngle_eval.comp (measurable_drive.prodMk measurable_fst)
    have h2 : Measurable fun e : CutRec => diskMapRead (flowAt (a m) e) :=
      measurable_diskMapRead.comp (measurable_flowAt _)
    have h3 : Measurable fun p : ℂ × ℂ => dh p.1 p.2 := by
      unfold dh
      exact (measurable_fst.sub (measurable_snd.mul
        (Complex.continuous_conj.measurable.comp measurable_fst))).div
        (measurable_const.sub measurable_snd)
    have h4 : Measurable fun e : CutRec => cis (B e - decodeAngle (enc e.2.1.1) e.1) := by
      unfold cis
      fun_prop
    have h5 : Measurable fun e : CutRec => cis (B e / 2) := by
      unfold cis
      fun_prop
    exact h3.comp (h5.prodMk (h4.mul h2))
  refine Measurable.of_eval fun q => ?_
  exact measurable_select (fun e m => newSeed (B e) a e m) hs
    (fun e => Nat.nth (survives a e) q) (measurable_nth a q)

/-! ### Where the new seeds lie -/

private theorem dense_meets {z : ℕ → ℂ} (hd : H ⊆ closure (range z)) {V : Set ℂ} (hV : IsOpen V)
    (hVH : V ⊆ H) (hne : V.Nonempty) (F : Finset ℕ) : ∃ m ∉ F, z m ∈ V := by
  have h1 : (V \ (F.image z : Set ℂ)).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    have h2 : Dense ((F.image z : Set ℂ)ᶜ) := (F.image z).finite_toSet.countable.dense_compl ℂ
    obtain ⟨y, hy1, hy2⟩ := h2.inter_open_nonempty V hV ⟨x, hx⟩
    exact ⟨y, hy1, hy2⟩
  have h3 : IsOpen (V \ (F.image z : Set ℂ)) := hV.sdiff (F.image z).finite_toSet.isClosed
  obtain ⟨y, hy⟩ := h1
  obtain ⟨_, hw, m, rfl⟩ := mem_closure_iff.1 (hd (hVH hy.1)) _ h3 hy
  exact ⟨m, fun hm => hw.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem z hm)), hw.1⟩

/-- The new seeds are dense and distinct, and every survivor is one of them. -/
theorem newSeeds_spec {z : SeedList} (hz : inHalf z) {u0 : ℂ} (hu0 : u0 ∈ H) {b : ℝ}
    (hb : b ∈ Ioo 0 (2 * π)) (e : CutRec) (hW : Continuous e.2.1.1) :
    let a := fun m => hd u0 (z m)
    (∀ m, survives a e m ↔ a m ∈ radialDomain e.2.1.1 e.1) ∧
    (∀ m, a m ∈ radialDomain e.2.1.1 e.1 →
      newSeed b a e m = dh (cis (b/2)) (cis (b - e.2.1.1 e.1) * radialMap e.2.1.1 e.1 (a m))) ∧
    inHalf (newSeeds b a e) ∧ (∀ q, survives a e (Nat.nth (survives a e) q)) ∧
    ∀ m, survives a e m → ∃ q, Nat.nth (survives a e) q = m := by
  intro a
  set W := e.2.1.1 with hWdef
  set t := e.1 with htdef
  have hdec : decodeAngle (enc W) = W := decodeAngle_enc hW
  have hsur (m : ℕ) : survives a e m ↔ a m ∈ radialDomain W t := by
    unfold survives
    rw [← hWdef, ← htdef, hdec]
  have hnew (m : ℕ) (hm : a m ∈ radialDomain W t) :
      newSeed b a e m = dh (cis (b/2)) (cis (b - W t) * radialMap W t (a m)) := by
    unfold newSeed diskMapRead flowAt
    dsimp only
    rw [← hWdef, ← htdef, hdec, if_pos hm]
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) :=
    (hW.comp continuous_real_toNNReal).continuousOn
  have hu' : cis (b/2) ∈ H := by
    show 0 < (cis (b/2)).im
    unfold cis
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hb.1]) (by linarith [hb.2])
  have hzH (m : ℕ) : z m ∈ H := hz.1.1 (mem_range_self m)
  have hHd : H ⊆ closure (range z) := hz.1.2
  have haD (m : ℕ) : a m ∈ D := hd_mem_D hu0 (hzH m)
  set Ω := radialDomain W t with hΩ
  have hΩo : IsOpen Ω := RadGen.isOpen_radialDomain hWc
  have hbij := RadGen.bijOn_radialInv hWc
  have hinv := RadGen.invOn_radial hWc
  have hmapD (x : ℂ) (hx : x ∈ Ω) : radialMap W t x ∈ D := by
    obtain ⟨d, hd', rfl⟩ := hbij.surjOn hx
    rwa [hinv.1 hd']
  have hrot (c : ℝ) (x : ℂ) (hx : x ∈ D) : cis c * x ∈ D := by
    rw [mem_D, norm_mul, norm_cis, one_mul]
    exact mem_D.1 hx
  set ψ : ℂ → ℂ := fun x => dh (cis (b/2)) (cis (b - W t) * radialMap W t x) with hψ
  have hψc : ContinuousOn ψ Ω := by
    have h1 : ContinuousOn (fun x => cis (b - W t) * radialMap W t x) Ω :=
      continuousOn_const.mul (RadGen.continuousOn_radialMap hWc)
    have h2 : ContinuousOn (dh (cis (b/2))) D := fun x hx =>
      (hasDerivAt_dh (one_sub_ne hx)).continuousAt.continuousWithinAt
    exact h2.comp h1 fun x hx => hrot _ _ (hmapD x hx)
  have hψH (x : ℂ) (hx : x ∈ Ω) : ψ x ∈ H := dh_mem hu' (hrot _ _ (hmapD x hx))
  have hψi : InjOn ψ Ω := fun x hx y hy h => by
    have h1 := injOn_dh hu' (hrot _ _ (hmapD x hx)) (hrot _ _ (hmapD y hy)) h
    have h2 := mul_left_cancel₀ (show cis (b - W t) ≠ 0 from Complex.exp_ne_zero _) h1
    rw [← hinv.2 hx, ← hinv.2 hy, h2]
  have hhit (w : ℂ) (hw : w ∈ H) (N : Set ℂ) (hN : IsOpen N) (hwN : w ∈ N) (F : Finset ℕ) :
      ∃ m ∉ F, a m ∈ Ω ∧ ψ (a m) ∈ N := by
    set d := hd (cis (b/2)) w with hdd
    have hdD : d ∈ D := hd_mem_D hu' hw
    set x0 := radialInv W t (cis (W t - b) * d) with hx0
    have hdw : cis (W t - b) * d ∈ D := hrot _ _ hdD
    have hx0Ω : x0 ∈ Ω := hbij.mapsTo hdw
    have hψx0 : ψ x0 = w := by
      have e1 : radialMap W t x0 = cis (W t - b) * d := hinv.1 hdw
      have e2 : cis (b - W t) * cis (W t - b) = 1 := by
        unfold cis
        rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
          show b - W t + (W t - b) = 0 by ring, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      show dh _ (cis (b - W t) * radialMap W t x0) = w
      rw [e1, ← mul_assoc, e2, one_mul]
      exact dh_hd hu' (sub_star_ne' hu' (subset_closure hw))
    set V : Set ℂ := H ∩ hd u0 ⁻¹' (Ω ∩ ψ ⁻¹' N) with hV
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hhd : ContinuousOn (hd u0) H := by
      unfold hd
      exact (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
        fun y hy => sub_star_ne' hu0 (subset_closure hy)
    have hVo : IsOpen V := hhd.isOpen_inter_preimage hHo (hψc.isOpen_inter_preimage hΩo hN)
    have hx0D : x0 ∈ D := RadSew.radialDomain_subset_D hx0Ω
    have hVne : V.Nonempty := by
      refine ⟨dh u0 x0, dh_mem hu0 hx0D, ?_⟩
      rw [mem_preimage, hd_dh hu0 (one_sub_ne hx0D)]
      exact ⟨hx0Ω, by rwa [mem_preimage, hψx0]⟩
    obtain ⟨m, hm, hmV⟩ := dense_meets hHd hVo inter_subset_left hVne F
    exact ⟨m, hm, hmV.2.1, hmV.2.2⟩
  have hinf : (setOf (survives a e)).Infinite := by
    intro hf
    obtain ⟨m, hm, hma, -⟩ := hhit (cis (b/2)) hu' univ isOpen_univ trivial hf.toFinset
    exact hm (hf.mem_toFinset.2 ((hsur m).2 hma))
  have hnth (q : ℕ) : survives a e (Nat.nth (survives a e) q) := Nat.nth_mem_of_infinite hinf q
  have hval (q : ℕ) : newSeeds b a e q = ψ (a (Nat.nth (survives a e) q)) :=
    hnew _ ((hsur _).1 (hnth q))
  have hex (m : ℕ) (hm : survives a e m) : ∃ q, Nat.nth (survives a e) q = m :=
    ⟨Nat.count (survives a e) m, Nat.nth_count hm⟩
  refine ⟨hsur, hnew, ⟨⟨?_, ?_⟩, ?_⟩, hnth, hex⟩
  · rintro _ ⟨q, rfl⟩
    show newSeeds b a e q ∈ H
    rw [hval]
    exact hψH _ ((hsur _).1 (hnth q))
  · intro w hw
    refine mem_closure_iff.2 fun N hN hwN => ?_
    obtain ⟨m, -, hmΩ, hmN⟩ := hhit w hw N hN hwN ∅
    obtain ⟨q, hq⟩ := hex m ((hsur m).2 hmΩ)
    refine ⟨_, hmN, q, ?_⟩
    rw [hval, hq]
  · intro q q' h
    rw [hval, hval] at h
    have h1 := hψi ((hsur _).1 (hnth q)) ((hsur _).1 (hnth q')) h
    have h2 : z (Nat.nth (survives a e) q) = z (Nat.nth (survives a e) q') := by
      have h3 := congrArg (dh u0) h1
      rwa [dh_hd hu0 (sub_star_ne' hu0 (subset_closure (hzH _))),
        dh_hd hu0 (sub_star_ne' hu0 (subset_closure (hzH _)))] at h3
    exact Nat.nth_injective hinf (hz.2 h2)

end IGBlueprint.Lib.N36_3
