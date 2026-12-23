import IGBlueprint.Lib.N64_5FinOld

/-!
# Node 64.5: the bands (`BandStep`)

`exists_setup`: the curves of the fusion have the traces of `Setup`. `bandStep` reads the clauses of the statement from `Setup.result`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem rim_trace pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim)
open IGBlueprint.Lib.N60_4Fin (part_start part_finish part_tr)
open IGBlueprint.Lib.N63_6Fin (cont_toRight toRight_cl)

local notation "I" => unitInterval

section

variable {d : Fusion}

theorem root_right : rootedArm d .right = (intrinsic d (Fusion.side d)).map (Fusion.side d).toRight := by unfold rootedArm; rw [orient_right]
theorem root_left : rootedArm d .left = (intrinsic d (Fusion.side d).opp).map (Fusion.side d).toRight := by unfold rootedArm; rw [orient_left]

theorem changed_self : changed d (Fusion.side d) = (newPart d .right).join (back d) := by
  show (if (Fusion.side d).orient (Fusion.side d) = .left then _ else _) = _
  rw [orient_self]; rfl

theorem changed_opp : changed d (Fusion.side d).opp = newPart d .left := by
  show (if (Fusion.side d).orient (Fusion.side d).opp = .left then _ else _) = _
  rw [orient_opp]; rfl

theorem joined_self : joined d (Fusion.side d) = (newPart d .right).join (retained d) := by
  show (newPart d ((Fusion.side d).orient (Fusion.side d))).join (((Fusion.side d).orient (Fusion.side d)).select (oppo d) (retained d)) = _
  rw [orient_self]; rfl

theorem joined_opp : joined d (Fusion.side d).opp = (newPart d .left).join (oldBanks d (Fusion.side d).opp) := by
  show (newPart d ((Fusion.side d).orient (Fusion.side d).opp)).join (((Fusion.side d).orient (Fusion.side d).opp).select (oppo d) (retained d)) = _
  rw [orient_opp]; rfl

theorem inc_toRight (S : Set Sph) : inclusion d '' ((Fusion.side d).toRight '' S) = upp d '' S := (image_comp _ _ _).symm

theorem upp_toRight (S : Set Sph) : upp d '' ((Fusion.side d).toRight '' S) = inclusion d '' S := by
  rw [image_image]; exact image_congr fun x _ => upp_right x

theorem upp_pt0 : upp d (pt 0) = inclusion d (pt 0) := by
  show inclusion d ((Fusion.side d).toRight (pt 0)) = _
  congr 1; cases Fusion.side d <;> [exact N43_3Fin.mirror_zero; rfl]

theorem upp_pole : upp d pole = inclusion d pole := by
  show inclusion d ((Fusion.side d).toRight pole) = _
  rw [toRight_pole]

/-- The facts on a rooted arm. -/
theorem arm_facts (hA : Arms d) (s : Side) : ((intrinsic d s).map (Fusion.side d).toRight).Simple ∧
    ((intrinsic d s).map (Fusion.side d).toRight).trace ⊆ closure half ∧ ((intrinsic d s).map (Fusion.side d).toRight).run 0 = pt 0 ∧
    ((intrinsic d s).map (Fusion.side d).toRight).run 1 = pole ∧
    upp d '' ((intrinsic d s).map (Fusion.side d).toRight).trace = inclusion d '' (intrinsic d s).trace := by
  obtain ⟨χ, T⟩ := root_trk hA s
  have hc : ContinuousOn (Fusion.side d).toRight (intrinsic d s).trace := (cont_toRight _).continuousOn
  have hi : Function.Injective (Fusion.side d).toRight := fun x y e => by
    rw [← N1_1.toRight_invol (Fusion.side d) x, e, N1_1.toRight_invol]
  have ht := N54_1Fin.trace_map_on hc
  have hr0 : ((intrinsic d s).map (Fusion.side d).toRight).run (χ 0) = _ := T.run 0 mem0
  have hr1 : ((intrinsic d s).map (Fusion.side d).toRight).run (χ 1) = _ := T.run 1 mem1
  rw [T.left] at hr0
  rw [T.right] at hr1
  refine ⟨N59_2.map_simple (hA.simple s) (cont_toRight _) hi, ?_, hr0.trans ?_, hr1.trans ?_, ?_⟩
  · rw [ht]; rintro _ ⟨x, hx, rfl⟩; exact toRight_cl _ (hA.sub s hx)
  · rw [show (intrinsic d s).run 0 = pt 0 from hA.start s]; cases Fusion.side d <;> [exact N43_3Fin.mirror_zero; rfl]
  · rw [show (intrinsic d s).run 1 = pole from hA.finish s]; exact toRight_pole _
  · rw [ht, image_image]; exact image_congr fun x _ => upp_right x

/-- **The curves of the fusion have the traces of the plane theorem.** -/
theorem exists_setup (h : Base d) : ∃ (R : Curve) (τ r₀ r₁ w₀ : ℝ),
    Setup (Fusion.side d) (intrinsic d) (oldBanks d) (changed d) (joined d) R (inclusion d) (inclusion d '' half) τ r₀ r₁ w₀ ∧
      inclusion d '' (R.run '' Icc r₀ 1) = (back d).trace := by
  obtain ⟨hl, -, w₀, hw₀, e1, e2, e3⟩ := lapStep d h
  have hG := h.good
  have hA := arms_of h
  have hf := h.foot
  obtain ⟨hw, ew, hff⟩ := foot_lap hf
  obtain ⟨R, R1, R2, R3, R4⟩ := ray_curve (Fusion.side d)
  obtain ⟨r₀, hr₀, q1, q2⟩ := ray_lap R1 R3 R4 hw.2
  obtain ⟨r₁, hr₁, q3, q4⟩ := ray_lap R1 R3 R4 (show (-1 : ℝ) < 0 by norm_num)
  obtain ⟨τ, hτ, t1, t2, t3⟩ := exists_foot hA hf
  have hW := side_simple hl
  have hE := inc_embeds hG
  have hord := hl.1.2.1
  rw [ew] at q1
  set F := inclusion d with hF
  have hAcl := h.inn.2.2.1
  have hRo : ∀ x, x ∈ R.trace → x ≠ pt 0 → x ≠ pole → x ∈ (Fusion.side d).physicalRay := fun x hx h0 h1 => by
    rw [← R4]; exact (trace_split R1 x).2 ⟨hx, fun e => h0 (e.trans R2), fun e => h1 (e.trans R3)⟩
  have ne0 : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (intrinsic d s).run t ≠ pt 0 ∧ (intrinsic d s).run t ≠ pole := fun s t ht =>
    ⟨fun e => ht.1.ne' (hA.simple s ⟨ht.1.le, ht.2.le⟩ mem0 (e.trans (hA.start s).symm)),
      fun e => ht.2.ne (hA.simple s ⟨ht.1.le, ht.2.le⟩ mem1 (e.trans (hA.finish s).symm))⟩
  have hfreeA : ∀ t ∈ Ioo 0 τ, (intrinsic d (Fusion.side d)).run t ∉ R.trace := fun t ht hx => by
    obtain ⟨n1, n2⟩ := ne0 _ t ⟨ht.1, ht.2.trans hτ.2⟩
    exact t2 t ht (hRo _ hx n1 n2)
  have hfreeO : ∀ t ∈ Ioo (0 : ℝ) 1, (intrinsic d (Fusion.side d).opp).run t ∉ R.trace := fun t ht hx => by
    obtain ⟨n1, n2⟩ := ne0 _ t ht
    exact other_free hA hf t ht (hRo _ hx n1 n2)
  have hback : F '' (R.run '' Icc r₀ 1) = (back d).trace := by
    rw [q2, inc_toRight, show (back d).trace = _ from seg_trace' hG hw.2]
  have hlap : (oldBanks d).closed ∩ F '' closure half = F '' (R.run '' Icc r₁ 1) := by
    rw [old_inter hG hl, (lap_facts hG).2.2.2, q4, inc_toRight]
  have hr₀I : r₀ ∈ I := ⟨hr₀.1.le, hr₀.2.le⟩
  have hr10 : r₁ ≤ r₀ := by
    have h1 : R.run r₀ ∈ R.run '' Icc r₁ 1 := by
      rw [q4, q1, ← ew]; exact ⟨_, ⟨_, ⟨hw.1.le, hw.2.le⟩, rfl⟩, rfl⟩
    obtain ⟨r, hr, e⟩ := h1
    rw [← R1 ⟨hr₁.1.le.trans hr.1, hr.2⟩ hr₀I e]; exact hr.1
  have hRI : ∀ r ∈ Icc r₁ 1, r ∈ I := fun r hr => ⟨hr₁.1.le.trans hr.1, hr.2⟩
  have hRh : ∀ r ∈ Icc r₁ 1, R.run r ∈ closure half := fun r hr => by
    have h1 : R.run r ∈ R.run '' Icc r₁ 1 := ⟨r, hr, rfl⟩
    rw [q4] at h1
    obtain ⟨_, ⟨w, -, rfl⟩, e⟩ := h1
    rw [← e]; exact toRight_cl _ (lapAt_cl w)
  have hFi := hE.2.2.2.2.1
  have hτI : τ ∈ I := ⟨hτ.1.le, hτ.2.le⟩
  -- the points of the intrinsic sides over the old band
  have onR : ∀ s, ∀ t ∈ I, F ((intrinsic d s).run t) ∈ (oldBanks d).closed → t ≠ 0 ∧ (intrinsic d s).run t ∈ R.trace := fun s t ht hx => by
    have h1 : F ((intrinsic d s).run t) ∈ (oldBanks d).closed ∩ F '' closure half := ⟨hx, _, hA.sub s (run_mem _ ht), rfl⟩
    rw [hlap] at h1
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := h1
    have h2 := hFi (hRh r hr) (hA.sub s (run_mem _ ht)) e
    refine ⟨fun h0 => ?_, h2 ▸ run_mem R (hRI r hr)⟩
    rw [h0, show (intrinsic d s).run 0 = pt 0 from hA.start s, ← R2] at h2
    exact (hr₁.1.trans_le hr.1).ne' (R1 (hRI r hr) mem0 h2)
  have key : ∀ t ∈ Icc 0 τ, F ((intrinsic d (Fusion.side d)).run t) ∈ (oldBanks d).closed → t = τ := fun t ht hx => by
    obtain ⟨h0, h1⟩ := onR _ t ⟨ht.1, ht.2.trans hτ.2.le⟩ hx
    by_contra hne
    exact hfreeA t ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne hne⟩ h1
  have key' : ∀ t ∈ I, F ((intrinsic d (Fusion.side d).opp).run t) ∈ (oldBanks d).closed → t = 1 := fun t ht hx => by
    obtain ⟨h0, h1⟩ := onR _ t ht hx
    by_contra hne
    exact hfreeO t ⟨ht.1.lt_of_ne' h0, ht.2.lt_of_ne hne⟩ h1
  -- the new parts
  have hmt : matchTime d ∈ Ioo (0 : ℝ) 1 := hf.1.1
  obtain ⟨a1, a2, a3, a4, a5⟩ := arm_facts hA (Fusion.side d)
  obtain ⟨b1, b2, b3, b4, b5⟩ := arm_facts hA (Fusion.side d).opp
  rw [← root_right] at a1 a2 a3 a4
  rw [← root_left] at b1 b2 b3 b4 b5
  have nR : (newPart d .right).Simple ∧ (newPart d .right).start = _ ∧ (newPart d .right).finish = _ ∧ (newPart d .right).trace = _ :=
    piece_map a1 (upp_cont hG) (upp_inj hG) a2 mem0 ⟨hmt.1.le, hmt.2.le⟩ hmt.1
  have nL : (newPart d .left).Simple ∧ (newPart d .left).start = _ ∧ (newPart d .left).finish = _ ∧ (newPart d .left).trace = _ :=
    piece_map b1 (upp_cont hG) (upp_inj hG) b2 mem0 mem1 zero_lt_one
  have bR : beforeFoot d .right = matchTime d := rfl
  have bL : beforeFoot d .left = 1 := rfl
  rw [bR, a3, upp_pt0, t3, upp_toRight] at nR
  rw [bL, b3, b4, upp_pt0, upp_pole] at nL
  obtain ⟨c1, c2, c3, c4⟩ := nR
  obtain ⟨e4, e5, e6, e7⟩ := nL
  have e7' : (newPart d .left).trace = F '' (intrinsic d (Fusion.side d).opp).trace := e7.trans b5
  have c3' : (newPart d .right).finish = upp d (foot d) := c3
  have hfoot : F ((intrinsic d (Fusion.side d)).run τ) = upp d (foot d) := by rw [t1]; rfl
  obtain ⟨g1, g2, g3, -⟩ : (back d).Simple ∧ (back d).start = _ ∧ (back d).finish = _ ∧ _ := seg_facts hG (a := lapOf (foot d)) (b := 0) hw.2.ne
  rw [ew] at g2
  rw [lapAt_zero, upp_pole] at g3
  have hWcl : ∀ s, (oldBanks d s).trace ⊆ (oldBanks d).closed := fun s x hx => Or.inr (rim_of hx)
  have hpiece : (oldBanks d (Fusion.side d)).run '' Icc 0 w₀ = F '' (R.run '' Icc r₀ 1) := by
    rw [hback, ← (rev_facts g1).2.1, e3, part_tr _ le_rfl hw₀.1.le hw₀.2.le]
  -- the changed and the joined walks
  obtain ⟨i1, i2, i3, i4⟩ := N15_8Fin.join_facts c1 g1 (c3'.trans g2.symm) fun z hz hz' => by
    rw [c4] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    rw [g2, ← hfoot]
    have h1 : F ((intrinsic d (Fusion.side d)).run t) ∈ (oldBanks d).closed := by
      rw [← hback, ← hpiece] at hz'
      obtain ⟨u, hu, e⟩ := hz'
      show inclusion d _ ∈ _
      rw [← e]; exact hWcl _ (run_mem _ ⟨hu.1, hu.2.trans hw₀.2.le⟩)
    rw [key t ht h1]
  have hret : (retained d).Simple := by rw [e2]; exact N4_5B.simple_part (hW _) hw₀.1.le hw₀.2 le_rfl
  have hret0 : (retained d).start = upp d (foot d) := by rw [e2, part_start, e1]
  have hrett : (retained d).trace = (oldBanks d (Fusion.side d)).run '' Icc w₀ 1 := by rw [e2, part_tr _ hw₀.1.le hw₀.2.le le_rfl]
  have hret1 : (retained d).finish = pole := by rw [e2, part_finish]; exact (hl.1.2.2.1 _).2
  obtain ⟨j1, j2, j3, j4⟩ := N15_8Fin.join_facts c1 hret (c3'.trans hret0.symm) fun z hz hz' => by
    rw [c4] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    rw [hret0, ← hfoot]
    have h1 : F ((intrinsic d (Fusion.side d)).run t) ∈ (oldBanks d).closed := by
      rw [hrett] at hz'
      obtain ⟨u, hu, e⟩ := hz'
      show inclusion d _ ∈ _
      rw [← e]; exact hWcl _ (run_mem _ ⟨hw₀.1.le.trans hu.1, hu.2⟩)
    rw [key t ht h1]
  have hopp0 : (oldBanks d (Fusion.side d).opp).start = F pole := (hl.1.2.2.1 _).1.trans hE.2.1.symm
  obtain ⟨k1, k2, k3, k4⟩ := N15_8Fin.join_facts e4 (hW (Fusion.side d).opp) (e6.trans hopp0.symm) fun z hz hz' => by
    rw [e7'] at hz
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hz
    rw [hopp0, key' t ht (hWcl _ hz'), show (intrinsic d (Fusion.side d).opp).run 1 = pole from hA.finish _]
  refine ⟨R, τ, r₀, r₁, w₀, ?_, hback⟩
  exact {
    weak := weak_of h.inn.1
    conn := (N60_4Fin.closed_facts h.inn.1).2.isPreconnected
    sub := hAcl
    disks := h.inn.2.2.2
    st := hA.start
    fi := hA.finish
    rs := R1
    rz := R2
    rp := R3
    ray := R4
    hτ := hτ
    hr₀ := hr₀
    hq := t1.trans q1.symm
    freeA := hfreeA
    freeO := hfreeO
    chart := chart_inc hG
    hU := image_subset_iff.2 hE.2.2.2.2.2.1
    wW := weak_of hord.1
    cW := (N60_4Fin.closed_facts hord.1).2.isPreconnected
    subW := hord.2.2.1
    finW := (hl.1.2.2.1 _).2
    staW := (hl.1.2.2.1 _).1.trans hE.2.1.symm
    hr₁ := ⟨hr₁.1, hr10⟩
    lap := hlap
    hw₀ := hw₀
    seam := e1.trans (by rw [q1]; rfl)
    piece := hpiece
    sP := both (Fusion.side d) (by rw [changed_self]; exact ⟨i1, i3.trans c2, i4.trans g3⟩) (by rw [changed_opp]; exact ⟨e4, e5, e6⟩)
    tP := by rw [changed_self, i2, c4, hback]
    tP' := by rw [changed_opp, e7']
    sJ := both (Fusion.side d) (by rw [joined_self]; exact ⟨j1, j3.trans c2, j4.trans hret1⟩)
      (by rw [joined_opp]; exact ⟨k1, k3.trans e5, k4.trans (hl.1.2.2.1 _).2⟩)
    tJ := by rw [joined_self, j2, c4, hrett]
    tJ' := by rw [joined_opp, k2, e7'] }

theorem bandStep : BandStep := by
  intro d h hX
  obtain ⟨R, τ, r₀, r₁, w₀, hS, hb⟩ := exists_setup h
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hS.result
  have hG := h.good
  have hE := inc_embeds hG
  obtain ⟨hl, -⟩ := lapStep d h
  have hord := hl.1.2.1
  have hYcl : (liftY d).trace ⊆ (intrinsic d).closed := by rw [h.inn.2.1]; exact fun x hx hx' => (connectedComponentIn_subset _ _ hx') hx
  have hOcl : (old d).trace ⊆ (oldBanks d).closed := by rw [hord.2.1]; exact fun x hx hx' => (connectedComponentIn_subset _ _ hx') hx
  have hYc : ContinuousOn (inclusion d) (liftY d).trace := hE.2.2.2.1.mono (hYcl.trans h.inn.2.2.1)
  have hYt := N54_1Fin.trace_map_on hYc
  obtain ⟨y1, y2⟩ := N59_2.map_endpoints hYc
  have hjoin : (old d).finish = ((liftY d).map (inclusion d)).start := by rw [y1, h.start]; exact hE.2.1.symm
  have hXt : (liftX d).trace = (old d).trace ∪ inclusion d '' (liftY d).trace := by rw [hX, N7_3Fin.trace_join hjoin, hYt]
  obtain ⟨θ, hθ, u1, u2⟩ := N60_4Fin.join_split hjoin
  have hX0 : (liftX d).start = pole := by
    have h1 := congrArg Curve.start u1
    rw [part_start] at h1
    rw [hX]; exact h1.trans hl.1.1.1.2.1
  have hX1 : (liftX d).finish = pt 0 := by
    have h1 := congrArg Curve.finish u2
    rw [part_finish] at h1
    rw [hX]; exact h1.trans (by rw [y2, h.finish]; exact hE.1)
  refine ⟨bounds_of m1 m3 (fun h1 => N57_2Fin.south_out (m4 h1)) ((hS.sJ .left).2.1.trans (hE.1.trans hX1.symm)) ((hS.sJ .left).2.2.trans hX0.symm) ?_ ?_, m4,
    m5.trans hb, m2, m6⟩
  · have hA := rim_trace (pre_of_ordered h.inn.1)
    have hW := rim_trace (pre_of_ordered hord.1)
    have h1 : ∀ s, (joined d s).trace ⊆ (liftX d).trace := both (Fusion.side d)
      (by
        rw [hS.tJ, hXt]
        rintro x (⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact Or.inr (mem_image_of_mem _ (hA (rim_of (run_mem _ ⟨ht.1, ht.2.trans hS.hτ.2.le⟩))))
        · exact Or.inl (hW (rim_of (run_mem _ ⟨hS.hw₀.1.le.trans ht.1, ht.2⟩))))
      (by
        rw [hS.tJ', hXt]
        rintro x (⟨y, hy, rfl⟩ | hx)
        · exact Or.inr (mem_image_of_mem _ (hA (rim_of hy)))
        · exact Or.inl (hW (rim_of hx)))
    exact union_subset (h1 _) (h1 _)
  · rw [hXt, m2]
    exact union_subset (hOcl.trans subset_union_right) ((image_mono hYcl).trans (m6.trans subset_union_left))

end

end IGBlueprint.Lib.N64_5Fin
