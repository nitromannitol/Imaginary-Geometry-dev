import IGBlueprint.Lib.N64_6FinCod
import IGBlueprint.Lib.N57_2FinUnc
import IGBlueprint.Lib.N47_2FinLawFit
import IGBlueprint.Lib.N47_2FinLawUnq

/-!
# Node 64.6: a normalized code between the banks is the chart of a disk

`cham_mem`: the chamber of a chart between two simple walks is a disk of the pair. `code_same`: a normalized code has the map of each valid cell of its
disk, and the lifts of the derivative differ by a multiple of a full turn. `Cfl_eq`: so the two fields differ by a constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw

variable {K : ℝ} {L R : Curve} {sp : SphereMap} {g : ℂ → ℂ} {n : ℕ} {c : Cod} {Z : BankPair} {C : Chamber} {u : ℂ} {w : Word} {d : RoundCell}

theorem cht_geom (h : ChtRel L R n c) : Geom L R c.sp c.f :=
  ⟨sp_cont c, h.hol, h.val, h.inj, h.up, h.off, h.rgt, h.lft, h.far, h.ord⟩

/-- **The sides of the chart are arcs of the walks.** -/
theorem bank_sp (h : Geom L R sp g) (s : Side) (hS : (s.select L R).Simple) :
    bank sp s = ((s.select L R).between (sp (pt 0)) (sp pole)).openTrace := by
  have hs1 : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hmem : ∀ t, N14_1.rayFun s t ∈ closure half := fun t => by
    unfold N14_1.rayFun
    split_ifs
    · exact N9_8.realPt_mem_closure_half _
    · exact N17_2Chart.pole_mem
  have hpre : (s.select L R).precedes (sp (pt 0)) (sp pole) := by cases s; exacts [h.ord.1, h.ord.2]
  have hq0 : N14_1.rayFun s 0 = pt 0 := by rw [N14_1.rayFun_lt s one_pos]; simp [realPt]
  have hq1 : N14_1.rayFun s 1 = pole := by simp [N14_1.rayFun]
  have hreal : ∀ x : ℝ, sp (realPt x) = pt (g x) := fun x => h.val x (real_cl x)
  have hqc : ContinuousOn (fun t => sp (N14_1.rayFun s t)) (Icc 0 1) := h.cont.comp (N14_1.continuousOn_rayFun s) fun t _ => hmem t
  have hqi : InjOn (fun t => sp (N14_1.rayFun s t)) (Icc 0 1) := fun a ha b hb e =>
    congrArg Subtype.val (N14_1.injective_rayRaw s (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (h.inj (hmem a) (hmem b) e))
  have hqm : ∀ t ∈ Icc (0:ℝ) 1, sp (N14_1.rayFun s t) ∈ (s.select L R).trace := fun t ht => by
    rcases ht.2.lt_or_eq with h1 | h1
    · rw [N14_1.rayFun_lt s h1, hreal]
      refine h.mem_wall s ?_
      rw [mul_div_assoc, ← mul_assoc, hs1, one_mul]
      exact div_nonneg ht.1 (by linarith)
    · rw [h1, hq1]
      cases s
      exacts [h.far.1, h.far.2]
  have hmono := times_mono hS hqc hqi hqm (by simp only [hq0, hq1]; exact hpre)
  set ψ : ℝ → ℝ := fun t => (s.select L R).firstTime {sp (N14_1.rayFun s t)} with hψ
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr : ∀ t ∈ Icc (0:ℝ) 1, (s.select L R).run (ψ t) = sp (N14_1.rayFun s t) := fun t ht => N47_2Fin.first_run (hqm t ht)
  have hI : ∀ t, ψ t ∈ unitInterval := fun t => N4_1.firstTime_mem _ _
  have e0 : (s.select L R).run (ψ 0) = sp (pt 0) := by rw [hr 0 h01, hq0]
  have e1 : (s.select L R).run (ψ 1) = sp pole := by rw [hr 1 h11, hq1]
  have hlt : ψ 0 < ψ 1 := hmono h01 h11 zero_lt_one
  have hT : ((s.select L R).between (sp (pt 0)) (sp pole)).openTrace = (s.select L R).run '' Ioo (ψ 0) (ψ 1) := by
    rw [← e0, ← e1]; exact (N15_8Fin.run_arc hS (hI 0) (hI 1) hlt).2
  rw [hT]
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : 0 < s.sign * x := hx
    have h2 : (s.sign * x) / (1 + s.sign * x) ∈ Ioo (0:ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    have h3 : N14_1.rayFun s ((s.sign * x) / (1 + s.sign * x)) = realPt x := by
      rw [N14_1.rayFun_lt s h2.2]
      congr 1
      have h4 : (1:ℝ) + s.sign * x ≠ 0 := by positivity
      have h5 : 1 - (s.sign * x) / (1 + s.sign * x) = 1 / (1 + s.sign * x) := by field_simp; ring
      rw [h5]
      field_simp
      rw [sq, hs1, one_mul]
    exact ⟨ψ _, ⟨hmono h01 (Ioo_subset_Icc_self h2) h2.1, hmono (Ioo_subset_Icc_self h2) h11 h2.2⟩, by rw [hr _ (Ioo_subset_Icc_self h2), h3]⟩
  · rintro ⟨r, hr', rfl⟩
    obtain ⟨a, ha, e⟩ := N47_2FinLaw.between hS zero_le_one hqc hqm (hI 0) (hI 1) (Or.inl ⟨hr 0 h01, hr 1 h11⟩) hlt.le r (Ioo_subset_Icc_self hr')
    have hrI : r ∈ unitInterval := ⟨(hI 0).1.trans hr'.1.le, hr'.2.le.trans (hI 1).2⟩
    have ha0 : a ≠ 0 := fun h0 => hr'.1.ne' (hS hrI (hI 0) (e.trans (by rw [h0, hr 0 h01])))
    have ha1 : a ≠ 1 := fun h0 => hr'.2.ne (hS hrI (hI 1) (e.trans (by rw [h0, hr 1 h11])))
    have h2 : a < 1 := lt_of_le_of_ne ha.2 ha1
    have h3 : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    refine ⟨realPt (s.sign * a / (1 - a)), ⟨_, ?_, rfl⟩, by rw [e, N14_1.rayFun_lt s h2]⟩
    show 0 < s.sign * (s.sign * a / (1 - a))
    rw [mul_div_assoc, ← mul_assoc, hs1, one_mul]
    exact div_pos h3 (by linarith)

/-- **The chamber of a chart is a disk.** -/
theorem cham_mem (hs : ∀ s, (Z s).Simple) (h : Geom (Z .left) (Z .right) sp g) :
    let C : Chamber := ⟨pt '' (g '' H), sp pole, sp (pt 0)⟩
    C ∈ Z.disks ∧ Z.fits C sp := by
  intro C
  have hf : Z.fits C sp := ⟨h.strip, fun s => by
    have h1 := bank_sp h s (by cases s; exacts [hs _, hs _])
    cases s <;> exact h1⟩
  exact ⟨⟨h.far, ⟨h.ord.1.1, h.ord.2.1⟩, fun s => by cases s; exacts [h.ord.1, h.ord.2], sp, hf⟩, hf⟩

/-- **A code with the same normalization is the chart of the cell**, and the lifts of the derivative differ by full turns. -/
theorem code_gen {q : ℂ} (hs : ∀ s, (Z s).Simple) (hd : ∀ C ∈ Z.disks, C.U ⊆ half) (hc : ChtRel (Z .left) (Z .right) n c)
    (hn : ∃ z ∈ H, ‖z‖ = 1 ∧ c.f z = q) (hf' : Z.fits c.cham d.f) (hn' : ∃ z ∈ H, ‖z‖ = 1 ∧ d.f (pt z) = pt q)
    (T2 : PairLift (closure H) (localCoord d.f) d.turn) :
    EqOn c.sp d.f (closure half) ∧ EqOn c.f (localCoord d.f) (closure H) ∧ ∃ j : ℤ, ∀ z ∈ H, c.ar z = d.arg z + j * fullTurn := by
  have hG := cht_geom hc
  obtain ⟨hC, hf⟩ := cham_mem hs hG
  have hU : c.cham.U ⊆ half := hd _ hC
  obtain ⟨f2, -⟩ := hf'
  obtain ⟨z, hz, hz1, ez⟩ := hn'
  obtain ⟨y, hy, hy1, ey⟩ := hn
  obtain ⟨a, ha, hE⟩ := N17_2Chart.stripChart_unique (fun hp => N17_2Comp.pole_not_mem_half (hU hp)) hf.1 f2
  have ea : (a:ℂ) * y = z := by
    have h1 := hE (subset_closure ⟨y, hy, rfl⟩ : pt y ∈ closure half)
    rw [hc.val y (subset_closure hy), ey, ← ez] at h1
    exact (OnePoint.coe_injective (f2.2 (subset_closure ⟨z, hz, rfl⟩) (subset_closure ⟨_, dil_memH ha hy, rfl⟩) h1)).symm
  have ha1 : a = 1 := by
    have := congrArg norm ea
    rwa [norm_mul, hy1, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le] at this
  have hF : EqOn c.sp d.f (closure half) := fun x hx => by
    rw [hE hx, ha1]
    show d.f (dilation 1 x) = _
    congr 1
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt _ = pt z; simp
  have hF' : EqOn c.f (localCoord d.f) (closure H) := fun z hz => by
    show _ = value (d.f (pt z))
    rw [← hF (pt_cl hz), hc.val z hz]; rfl
  refine ⟨hF, hF', ?_⟩
  have T1 : PairLift (closure H) (localCoord d.f) c.tn := N57_2Fin.pair_congr ⟨c.tn_cont, hc.pair⟩ hF'
  have hI : Complex.I ∈ closure H := subset_closure (show (0 : ℝ) < Complex.I.im by simp)
  have h2I : 2 * Complex.I ∈ closure H := subset_closure (show (0 : ℝ) < (2 * Complex.I).im by simp)
  have hne : Complex.I ≠ 2 * Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
  obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff (T1.2 _ hI _ h2I hne).1 (T2.2 _ hI _ h2I hne).1
  have hdi : DifferentiableOn ℂ (localCoord d.f) H := hc.hol.congr fun z hz => (hF' (subset_closure hz)).symm
  have hin : InjOn (localCoord d.f) H := fun z hz x hx e =>
    hG.ginj (subset_closure hz) (subset_closure hx) ((hF' (subset_closure hz)).trans (e.trans (hF' (subset_closure hx)).symm))
  have hA := N57_2Fin.turn_arg hdi hin (N27_3Fin.pairLift_mono T2 subset_closure)
  refine ⟨j, fun z hz => ?_⟩
  have h1 := ((hA.2 z hz).comp (seq_punct z)).add_const (j * fullTurn)
  refine tendsto_nhds_unique (hc.arg z hz) (h1.congr' ?_)
  have h2 : ∀ᶠ m : ℕ in atTop, z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) ∈ {z}ᶜ ∩ H :=
    (seq_punct z).eventually (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_H.mem_nhds hz)))
  filter_upwards [h2] with m hm
  have h3 := (N47_2FinLaw.pair_const T1 T2 (subset_closure hz) (subset_closure hm.2) (fun e => hm.1 e.symm) hI h2I hne).trans hj
  show d.turn z _ + _ = _
  linarith

/-- **A normalized code is the chart of the cell**, and the lifts of the derivative differ by full turns. -/
theorem code_same (hs : ∀ s, (Z s).Simple) (hd : ∀ C ∈ Z.disks, C.U ⊆ half) (hc : ChtRel (Z .left) (Z .right) n c) (hn : Nrm n c)
    (hv : d.coverValid K w u Z c.cham) :
    EqOn c.sp d.f (closure half) ∧ EqOn c.f (localCoord d.f) (closure H) ∧ ∃ j : ℤ, ∀ z ∈ H, c.ar z = d.arg z + j * fullTurn := by
  obtain ⟨hf', ⟨z, hz, hz1, ez⟩, ⟨T2, -, -⟩, -, -⟩ := hv
  obtain ⟨y, hy, hy1, ey⟩ := hn
  have hj : sInf {i | pt (planeList i) ∈ c.cham.U} = n := by
    refine le_antisymm (Nat.sInf_le ?_) (le_csInf ⟨n, ?_⟩ fun i hi => ?_)
    · exact ⟨_, ⟨y, hy, ey⟩, rfl⟩
    · exact ⟨_, ⟨y, hy, ey⟩, rfl⟩
    · by_contra hlt
      obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := hi
      exact hc.first i (not_le.1 hlt) x hx (OnePoint.coe_injective e)
  rw [hj] at ez
  exact code_gen hs hd hc ⟨y, hy, hy1, ey⟩ hf' ⟨z, hz, hz1, ez⟩ T2

/-- The hypotheses of the conformal maps for a code. -/
theorem okc_of (hs : ∀ s, (Z s).Simple) (hj : InjOn (coverDisk u) Z.occupied) (hu : u ∈ H)
    (hc : ChtRel (Z .left) (Z .right) n c) : Okc u c := by
  have hG := cht_geom hc
  obtain ⟨hC, hf⟩ := cham_mem hs hG
  refine ⟨hc.hol, hc.up, fun z hz x hx e => ?_⟩
  have hO : ∀ y ∈ H, pt (c.f y) ∈ Z.occupied := fun y hy => mem_iUnion₂.2 ⟨_, hC, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
  have h1 : coverOut u (pt (c.f z)) = coverOut u (pt (c.f x)) := by
    have h2 : ∀ y ∈ H, coverOut u (pt (c.f y)) = pt (cvo u (c.f y)) := fun y hy => by
      rw [N57_2Fin.coverOut_pt hu (hc.up y hy)]
      show _ = pt (value (coverOut u (pt (c.f y))))
      rw [N57_2Fin.coverOut_pt hu (hc.up y hy)]; rfl
    rw [h2 z hz, h2 x hx]; exact congrArg pt e
  have hT : Function.Injective (toOut u) := fun a b h => N36_2Fin.inj_toHalf hu (by
    have := congrArg exchange h
    unfold toOut at this
    simp only [Function.comp_apply] at this
    rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this)
  exact hG.ginj (subset_closure hz) (subset_closure hx) (OnePoint.coe_injective (hj (hO z hz) (hO x hx) (hT h1)))

end IGBlueprint.Lib.N64_6Fin
