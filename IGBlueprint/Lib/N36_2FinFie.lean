import IGBlueprint.Lib.N36_2FinFieOrd
import IGBlueprint.Lib.N36_2FinFieLaw
import IGBlueprint.Lib.N36_2FinAsmA
import IGBlueprint.Lib.N34_5FinChAsm
import IGBlueprint.Lib.N34_5Fin
import IGBlueprint.Lib.N34_5FinGro

/-!
# Node 36.2, step `FieldStep`: the curve determines the field

`raw_read`: the field of the disk at a mark is read from the walls, the past, the field off the disk and the contour in the disk. The
first three are independent of the field of the disk (`cellLaw`), so for almost every value of them the field is a function of the
contour in the disk (`from_mark`). `fieldStep`: this contour is the value of the graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N32_3Fin (ctr dy_sub recovers_std pastStep Smp)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N34_5FinPrj
open IGBlueprint.Lib.N27_5FinHR (Val val0)

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {F : WPField (sd k).r → PlaneRay} {j : ℕ}

/-- The contour in the disk. -/
def tr' (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Curve :=
  (len k u q L R j h).traversalOf (q j) ((ctr k h).side (q j) .right)

/-- The disk at a mark is a scaled disk of the future. -/
theorem fit_len {L R : ℕ → PlaneField → Ray} {h : PlaneField} (hS : Sites q u) (G : Geo k q (L · h) (R · h) (ctr k h))
    (ha : h ∈ act k u q j) : Fit k (L j h) (R j h) (len k u q L R j h) := by
  have hu := (G.prj_act hS j).1 ha
  have h1 : ∃ l : Lens, l.atWalls k (wls (L j h) (R j h)) .right ∧ l.scaled ∧ u ∈ points (l.window (q j)) := by
    rcases le_or_gt k 2 with hk | hk
    · obtain ⟨⟨l, hl, hs⟩, h2⟩ := G.one hk j
      exact ⟨l, hl, hs, by rw [(h2 l hl).1]; exact hu⟩
    · obtain ⟨l, hl, hs, h2⟩ := (G.many hk j .right).2.1 _ ⟨u, hu, rfl⟩
      exact ⟨l, hl, hs, by rw [h2]; exact mem_connectedComponentIn hu⟩
  obtain ⟨l, h2, h3, h4⟩ := h1
  have h5 : u - q j ∈ l.physical := by
    rw [points_window] at h4
    obtain ⟨p, hp, he⟩ := h4
    rwa [← he, show (fun x => x + q j) p - q j = p from add_sub_cancel_right _ _]
  have h6 : (len k u q L R j h).atWalls k (wls (L j h) (R j h)) .right ∧ (len k u q L R j h).scaled ∧ u - q j ∈ (len k u q L R j h).physical :=
    Classical.epsilon_spec (p := fun l : Lens => l.atWalls k (wls (L j h) (R j h)) .right ∧ l.scaled ∧ u - q j ∈ l.physical) ⟨l, h2, h3, h5⟩
  exact ⟨h6.1, h6.2.1⟩

/-- The unsigned field of the disk. -/
def rw' (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : HField :=
  (len k u q L R j h).unsigned k (q j) (sec k L j h)

/-- The walls, the past and the field off the disk. -/
def bas (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Walls × Curve × Patch :=
  (wal L R j h, pst k q j h, N34_5Fin.off k u q L R j h)

section Prod
variable {Ω X G : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace G] {P : Measure Ω}

theorem given_prod [IsFiniteMeasure P] {μ : Measure G} [IsProbabilityMeasure μ] {A : Ω → X} {f : Ω → G} (h : Given P A f fun _ => μ) :
    P.map (fun x => (A x, f x)) = (P.map A).prod μ := by
  obtain ⟨hA, hG, -, -, hr⟩ := h
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (hA.prodMk hG) (hs.prod ht), Measure.map_apply_of_aemeasurable hA hs]
  have h1 := hr s t hs ht
  rw [lintegral_const, Measure.restrict_apply_univ] at h1
  rw [mul_comm]
  exact h1

end Prod

theorem cell (B : Base k u q L R) (j : ℕ) : Given (lawAt k u q j) (bas k u q L R j) (rw' k u q L R j) (fun _ => (plainHeights (dual k)).law) := by
  have h := (B.cells j u).2.2
  rw [← lawAt_eq B j] at h
  exact h

theorem tr_aem (B : Base k u q L R) (j : ℕ) : AEMeasurable (tr' k u q L R j) (lawAt k u q j) := by
  have h := (B.cells j u).2.1
  rw [← lawAt_eq B j] at h
  obtain ⟨h1, f, hf, hfe⟩ := h
  exact (hf.comp_aemeasurable h1).congr hfe

/-- The field of the disk has the boundary value. -/
theorem val_ae (B : Base k u q L R) (j : ℕ) : ∀ᵐ h ∂lawAt k u q j, Val (-rw' k u q L R j h) (val0 (dual k)) := by
  have := N34_5FinDsk.fin_lawAt B j
  have := N34_5FinDsk.prob_plain k
  have h1 := cell B j
  have h2 : ∀ᵐ f ∂(plainHeights (dual k)).law, Val (-f) (val0 (dual k)) := by
    have h3 := ae_val (dual k)
    rw [← law_neg] at h3
    exact ae_of_ae_map N34_5FinDsk.meas_neg.aemeasurable h3
  have h4 : ∀ᵐ p ∂((lawAt k u q j).map (bas k u q L R j)).prod (plainHeights (dual k)).law, Val (-p.2) (val0 (dual k)) :=
    Measure.quasiMeasurePreserving_snd.ae h2
  rw [← given_prod h1] at h4
  exact ae_of_ae_map (h1.1.prodMk h1.2.1) h4

/-- **The field of the disk is read from the exterior and the contour in the disk.** -/
theorem raw_read (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (hu : u ∈ dyadicSeeds ⊤) (j : ℕ) :
    Recovers (lawAt k u q j) (fun h => (bas k u q L R j h, tr' k u q L R j h)) (rw' k u q L R j) := by
  have hP := isProb_plaw (good B.flow)
  have := N34_5FinDsk.fin_lawAt B j
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨en, -, hen⟩ := N31_7Fin.exists_enum_inj
  have hem : ∀ i, en i ∈ dyadicSeeds ⊤ := fun i => by
    have : en i ∈ N31_2Fin.dy := hen ▸ mem_range_self i
    exact this
  have hb := (cell B j).1
  have ht := tr_aem B j
  have hbt : AEMeasurable (fun h => (bas k u q L R j h, tr' k u q L R j h)) (lawAt k u q j) := hb.prodMk ht
  let C : PlaneField → ℕ → ℕ → Bool := fun h i m => decide (h ∈ ordE k u q L R j (en i) (en m))
  have r1 : Recovers (lawAt k u q j) (bas k u q L R j) C :=
    N30_4FinJoi.recovers_pi hb fun i => N30_4FinJoi.recovers_pi hb fun m => ord_read B hF hf j (hem i) (hem m)
  have r2 : Recovers (lawAt k u q j) (fun h => (bas k u q L R j h, tr' k u q L R j h)) (fun h => (pst k q j h, C h, tr' k u q L R j h)) := by
    obtain ⟨-, g, hg, hge⟩ := r1
    refine ⟨hbt, fun p => (p.1.2.1, g p.1, p.2), measurable_fst.snd.fst.prodMk ((hg.comp measurable_fst).prodMk measurable_snd), ?_⟩
    filter_upwards [hge] with h h1
    show (_, g (bas k u q L R j h), _) = _
    rw [h1]; rfl
  have hX : AEMeasurable (fun h => (pst k q j h, C h, tr' k u q L R j h)) (lawAt k u q j) := by
    obtain ⟨-, g, hg, hge⟩ := r2
    exact (hg.comp_aemeasurable hbt).congr hge
  obtain ⟨-, ψ, -, hψ⟩ := N32_3Fin.field_read B.flow hF (B.left j).2 (B.right j).2 pastStep
  refine Recovers.trans r2 (recovers_std (std_at j) hX (cell B j).2.1
    (D := {h | (h ∈ act k u q j ∧ Ok k F u q L R j h) ∧ (Geo k q (L · h) (R · h) (ctr k h) ∧
      ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) ∧ ψ (ctr k h) = reduceField (period k) h ∧ Val (-rw' k u q L R j h) (val0 (dual k))})
    (by
      have o1 : ∀ᵐ h ∂lawAt k u q j, Ok k F u q L R j h := (law_ac j).ae_le (ok_ae B hF j)
      have o2 : ∀ᵐ h ∂lawAt k u q j, Geo k q (L · h) (R · h) (ctr k h) := (law_ac j).ae_le B.geo
      have o3 : ∀ᵐ h ∂lawAt k u q j, ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e := (law_ac j).ae_le hf
      have o4 : ∀ᵐ h ∂lawAt k u q j, ψ (ctr k h) = reduceField (period k) h := (law_ac j).ae_le hψ
      filter_upwards [mem_act_ae B j, o1, o2, o3, o4, val_ae B j] with h h1 h2 h3 h4 h5 h6
        using ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩) ?_)
  rintro h ⟨⟨a1, O1⟩, ⟨G1, e1, E1⟩, p1, v1⟩ h' ⟨⟨a2, O2⟩, ⟨G2, e2, E2⟩, p2, v2⟩ he
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  obtain ⟨he2, he3⟩ := Prod.mk.inj he2
  have m1 := mark_lens B.sites G1 a1
  have m2 := mark_lens B.sites G2 a2
  have hw : wal L R j h' = wal L R j h := same_wls B.sites.dy G1 G2 j he1 ⟨_, m1.1⟩ ⟨_, m2.1⟩
  have hl : len k u q L R j h' = len k u q L R j h := by unfold len; rw [hw]
  have b2 := O2.blk a2
  rw [hl] at b2
  have b1 := O1.blk a1
  -- the blocks agree
  have c1 : (len k u q L R j h).inCoordinates (q j) ((ctr k h).side (q j) .right) (tr' k u q L R j h) :=
    Classical.epsilon_spec b1.ord.2.2.2.exists
  have c2 : (len k u q L R j h).inCoordinates (q j) ((ctr k h').side (q j) .right) (tr' k u q L R j h') := by
    unfold tr'; rw [hl]; exact Classical.epsilon_spec b2.ord.2.2.2.exists
  have hblk : (len k u q L R j h).block (q j) ((ctr k h).side (q j) .right) =
      (len k u q L R j h).block (q j) ((ctr k h').side (q j) .right) := by
    rw [← c1.2.2.2, ← c2.2.2.2, he3]
  have hη := det O1.good.world (dy_sub (q j)) O1.good.full O2.good.world O2.good.full N32_3Fin.Good.mem_z he1 b1 b2 hblk m1.2 hu
    fun a ha b hb had hbd => by
      obtain ⟨i, rfl⟩ : a ∈ range en := by rw [hen]; exact ha
      obtain ⟨m, rfl⟩ : b ∈ range en := by rw [hen]; exact hb
      have h3 := decide_eq_decide.1 (congrFun (congrFun he2 i) m)
      have h4 : h ∈ plc k u q L R j (en i) (en m) := ⟨a1, had, hbd⟩
      have h5 : h' ∈ plc k u q L R j (en i) (en m) := by
        refine ⟨a2, ?_, ?_⟩ <;> unfold dsk <;> rw [hl]
        · exact had
        · exact hbd
      exact ⟨fun h6 => (h3.1 ⟨h6, h4⟩).1, fun h6 => (h3.2 ⟨h6, h5⟩).1⟩
  have hc : ctr k h = ctr k h' := congrArg Contour.mk hη
  have hr : reduceField (period k) h = reduceField (period k) h' := by rw [← p1, ← p2, hc]
  obtain ⟨n, hn⟩ := N21_2.reduce_eq_iff.1 hr
  -- the fields differ by a constant
  obtain ⟨d, hd⟩ : ∃ d : ℝ, sec k L j h' = shift (sec k L j h) d := by
    refine ⟨(n * period k + (L j h').groundIndex * (Seed.flow k 0 0).r) - (L j h).groundIndex * (Seed.flow k 0 0).r, ?_⟩
    show shift h' _ = shift (shift h _) _
    rw [hn, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_sub_cancel]
  obtain ⟨d1, d2, d3, a, ha, d4⟩ := N34_5FinDsk.det_mark E1 j a1
  have hi := (N34_5FinDsk.det_facts d1 d2 d3 ha d4 rfl).1
  have hs : rw' k u q L R j h' = shift (rw' k u q L R j h) d := by
    unfold rw'
    rw [hl, hd]
    exact uns_shift d1 hi k (q j) _ d
  rw [hs] at v2
  rw [hs, shift_pin v1 v2]

/-- **The curve determines the field**, from one mark which is before the target with positive probability. -/
theorem from_mark (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (hu : u ∈ dyadicSeeds ⊤) (j : ℕ) (h0 : lawAt k u q j ≠ 0)
    {G : HGraph} (hG : Measurable G) (hT : ∀ᵐ h ∂lawAt k u q j, tr' k u q L R j h = G (-rw' k u q L R j h)) :
    Recovers (J (dual k)) G id := by
  have := N34_5FinDsk.fin_lawAt B j
  have := N34_5FinDsk.prob_plain k
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨-, Φ, hΦ, hΦe⟩ := raw_read B hF hf hu j
  have hC := cell B j
  have hn : Measurable fun T : HField => -T := N34_5FinDsk.meas_neg
  have hm : Measurable fun p : (Walls × Curve × Patch) × HField => Φ (p.1, G (-p.2)) :=
    hΦ.comp (measurable_fst.prodMk (hG.comp (hn.comp measurable_snd)))
  have hS : MeasurableSet {p : (Walls × Curve × Patch) × HField | Φ (p.1, G (-p.2)) = p.2} := measurableSet_eq_fun hm measurable_snd
  have h1 : ∀ᵐ p ∂(lawAt k u q j).map (fun h => (bas k u q L R j h, rw' k u q L R j h)), Φ (p.1, G (-p.2)) = p.2 := by
    refine (ae_map_iff (hC.1.prodMk hC.2.1) hS).2 ?_
    filter_upwards [hΦe, hT] with h h2 h3
    rw [← h3]; exact h2
  rw [given_prod hC] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : (lawAt k u q j).map (bas k u q L R j) ≠ 0 := fun h => h0 ((Measure.map_eq_zero_iff hC.1).1 h)
  have : NeBot (ae ((lawAt k u q j).map (bas k u q L R j))) := ae_neBot.2 h3
  obtain ⟨y, hy⟩ := h2.exists
  have hg : Measurable fun c : Curve => -Φ (y, c) := hn.comp (hΦ.comp measurable_prodMk_left)
  refine ⟨hG.aemeasurable, fun c => -Φ (y, c), hg, ?_⟩
  rw [← law_neg]
  refine (ae_map_iff hn.aemeasurable (measurableSet_eq_fun (hg.comp hG) measurable_id)).2 ?_
  filter_upwards [hy] with f h4
  show -Φ (y, G (-f)) = -f
  rw [show Φ (y, G (-f)) = f from h4]

end IGBlueprint.Lib.N36_2Fin.Fie

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld

/-- **Step `FieldStep`: the curve determines the field.** -/
theorem fieldStep : FieldStep := by
  intro h3 h4 K hK G hG hL
  have hk := flw hK
  have hP := isProb_plaw (good hk)
  obtain ⟨F, hF⟩ := exists_version hk
  have d0 : (0 : ℂ) ∈ dyadicSeeds ⊤ := N32_2Fin.zero_mem_dy
  have d1 : (1 : ℂ) ∈ dyadicSeeds ⊤ := ⟨trivial, 0, 1, 0, by simp⟩
  obtain ⟨q, hq, -⟩ := exists_sites (fun _ => 0) 0
  -- one mark before a target with positive probability is enough
  have key : ∀ u ∈ dyadicSeeds ⊤, ∀ j, lawAt (dual K) u q j ≠ 0 → Recovers (J K) G id := by
    intro u hu j h0
    have hq' : Sites q u := ⟨hq.dense, hq.dy, hq.dy hu⟩
    obtain ⟨L, R, B, -, -⟩ := exists_base IGBlueprint.Lib.N32_3Fin.n32_3 h3 h4 hk hF hq'
    have hf : ∀ᵐ h ∂plaw (sd (dual K)), ∃ e, Fine (dual K) u q (L · h) (R · h) (ctr (dual K) h) e :=
      B.geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk hq' hg
    have h5 : ∀ᵐ h ∂lawAt (dual K) u q j, Fie.tr' (dual K) u q L R j h = G (-Fie.rw' (dual K) u q L R j h) := by
      have o1 : ∀ᵐ h ∂lawAt (dual K) u q j, Geo (dual K) q (L · h) (R · h) (ctr (dual K) h) := (law_ac j).ae_le B.geo
      have o2 : ∀ᵐ h ∂lawAt (dual K) u q j, ∀ l, Fit (dual K) (L j h) (R j h) l →
          trv (dual K) (q j) l h = G (fld (dual K) (q j) (L j) l h) := (law_ac j).ae_le (hL (q j) (L j) (R j) ⟨(B.left j).2, (B.right j).2⟩)
      filter_upwards [o1, o2, mem_act_ae B j] with h g1 g2 g3
      exact g2 _ (Fie.fit_len hq' g1 g3)
    have h6 := Fie.from_mark B hF hf hu j h0 hG h5
    rwa [dd hK] at h6
  obtain ⟨i₀, hi₀⟩ := hq.dy d0
  obtain ⟨i₁, hi₁⟩ := hq.dy d1
  by_cases c0 : lawAt (dual K) 1 q i₀ = 0
  · by_cases c1 : lawAt (dual K) 0 q i₁ = 0
    · exfalso
      have e0 : ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) 1 q i₀ := measure_eq_zero_iff_ae_notMem.1 (Measure.restrict_eq_zero.1 c0)
      have e1 : ∀ᵐ h ∂plaw (sd (dual K)), h ∉ act (dual K) 0 q i₁ := measure_eq_zero_iff_ae_notMem.1 (Measure.restrict_eq_zero.1 c1)
      obtain ⟨h, h5, h6, -, h7⟩ := (e0.and (e1.and (N32_3Fin.good_ctr hk hF 0))).exists
      have h8 : (ctr (dual K) h).through 0 = (ctr (dual K) h).through 1 := by
        unfold act tm at h5 h6
        rw [hi₀] at h5
        rw [hi₁] at h6
        exact le_antisymm (not_lt.1 h6) (not_lt.1 h5)
      have h9 := h7.thru.val 0 (mem_insert _ _)
      rw [h8, h7.thru.val 1 (Or.inr d1)] at h9
      exact one_ne_zero h9
    · exact key 0 d0 i₁ c1
  · exact key 1 d1 i₀ c0

end IGBlueprint.Lib.N36_2Fin

#print axioms IGBlueprint.Lib.N36_2Fin.fieldStep
