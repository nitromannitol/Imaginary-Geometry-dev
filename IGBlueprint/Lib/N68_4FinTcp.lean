import IGBlueprint.Lib.N68_4FinTch
import IGBlueprint.Lib.N68_4FinFre
import IGBlueprint.Lib.N63_7FinCur

/-!
# Node 68.4: the path touches its past when a block begins

`Br.tch`: at times just before the block of the seed `i` and just after its beginning the path is at a common point, which is not visited after the seed. The point is on the
boundary of the cell near the root, and in the occupied region of the seed: all seeds of this region are visited before `z i`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Base)
open IGBlueprint.Fusion (oldBanks joined inclusion)
open IGBlueprint.Fusion (old rPlus)

variable {A : Curve} {z : SeedList} {C : ℕ → Region} {f : ℕ → SphereMap} {B c : ℕ → Curve} {a : ℕ → ℝ} {d : Fusion}

/-- The end of the branch is a new point of its clock: late points of the past are late on the branch. -/
theorem Br.late (R : Br A z C c a) (i : ℕ) {σ₁ : ℝ} (hσ : σ₁ ∈ Ico 0 (a i)) : ∃ ε > 0, ∀ s ∈ Ioc (1 - ε) 1, s ∈ unitInterval →
    ∃ σ ∈ Ioc σ₁ (a i), (c i).run σ = ((c i).part 0 (a i)).run s := by
  have ha := R.aI i
  have hG : ContinuousOn (fun s => (c i).run (0 + (a i - 0) * s)) (Icc 0 1) := ((N17_2Window.continuous_run (c i)).comp (by fun_prop)).continuousOn
  obtain ⟨φ, K⟩ := N62_7Fin.exists_clocked hG
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, ((c i).part 0 (a i)).run (φ v) = (c i).run (a i * v) := fun v hv => by
    have := K.run v hv
    simp only [zero_add, sub_zero] at this
    rw [← this]
    show (Curve.ofFun fun s => (c i).run (0 + (a i - 0) * s)).run (φ v) = _
    simp only [zero_add, sub_zero]
  have hv₁ : σ₁ / a i ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hσ.1 ha.1.le, (div_le_one ha.1).2 hσ.2.le⟩
  have e₁ : a i * (σ₁ / a i) = σ₁ := mul_div_cancel₀ _ ha.1.ne'
  have hlt : φ (σ₁ / a i) < 1 := by
    refine lt_of_le_of_ne (K.maps hv₁).2 fun h1 => ?_
    have h2 : ∀ σ ∈ Icc σ₁ (a i), (c i).run σ = (c i).run σ₁ := fun σ hs => by
      have hv : σ / a i ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (hσ.1.trans hs.1) ha.1.le, (div_le_one ha.1).2 hs.2⟩
      have h3 : φ (σ / a i) = 1 := le_antisymm (K.maps hv).2 (h1 ▸ K.mono hv₁ hv (div_le_div_of_nonneg_right hs.1 ha.1.le))
      have h4 := hrun _ hv
      have h5 := hrun _ hv₁
      rw [h3, mul_div_cancel₀ _ ha.1.ne'] at h4
      rw [h1, e₁] at h5
      exact h4.symm.trans h5
    have h3 : ((c i).part 0 σ₁).trace = ((c i).part 0 (a i)).trace := by
      rw [N60_4Fin.part_tr _ le_rfl hσ.1 (hσ.2.le.trans ha.2), N60_4Fin.part_tr _ le_rfl ha.1.le ha.2]
      refine (image_mono (Icc_subset_Icc_right hσ.2.le)).antisymm ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s σ₁ with h4 | h4
      · exact ⟨s, ⟨hs.1, h4⟩, rfl⟩
      · exact ⟨σ₁, ⟨hσ.1, le_rfl⟩, (h2 s ⟨h4, hs.2⟩).symm⟩
    have h4 := (R.cut i).yes _ (R.strict i hσ)
    refine (R.cut i).no ?_
    unfold Curve.atPoint Curve.collarAt at h4 ⊢
    rwa [h3] at h4
  refine ⟨1 - φ (σ₁ / a i), by linarith, fun s hs hsI => ?_⟩
  obtain ⟨v, hv, rfl⟩ := K.surj hsI
  refine ⟨a i * v, ⟨?_, by nlinarith [hv.2, ha.1]⟩, (hrun v hv).symm⟩
  have h5 : σ₁ / a i < v := not_le.1 fun h => by
    have := K.mono hv hv₁ h
    linarith [hs.1]
  calc σ₁ = a i * (σ₁ / a i) := e₁.symm
    _ < _ := mul_lt_mul_of_pos_left h5 ha.1

/-- **The path touches its past at the beginning of the block.** -/
theorem Br.tch (D : Cd A z C f B) (R : Br A z C c a) (i : ℕ) (hB : Base d) (hP : (c i).part 0 (a i) = Fusion.past d) (hf : f i = Fusion.chart d)
    (hO : IsOpen (coverIn d.u '' (joined d).occupied)) (hocc : ∀ j, pt (z j) ∈ coverIn d.u '' (joined d).occupied → tm A z j < tm A z i)
    (hfin : (Fusion.past d).finish = f i pole) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ Ioo (A.firstIn (C i) - ε) (A.firstIn (C i)), ∃ p' ∈ Ioo (A.firstIn (C i)) (A.firstIn (C i) + ε), 0 ≤ p ∧ crv A p = crv A p' ∧
      ∀ t ∈ Icc (tm A z i) 1, crv A p ≠ crv A t := by
  obtain ⟨m1, m2⟩ := D.mem_block i
  obtain ⟨l1, l2, l3, -⟩ := D.clock i
  have hAc : Continuous A.run := N17_2Window.continuous_run A
  have hAcl : ∀ t ∈ unitInterval, A.run t ∈ closure half := fun t ht => run_cl D.tr ht
  obtain ⟨E1, E2⟩ := D.ends i
  -- the occupied region is not visited after the seed
  have hno : ∀ t ∈ Icc (tm A z i) 1, A.run t ∉ coverIn d.u '' (joined d).occupied := fun t ht hx => by
    have tI := (D.reg i).1
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, D.at_seed] at hx; exact lt_irrefl _ (hocc i hx)
    · obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 (hO.preimage hAc) t hx
      obtain ⟨m, hm⟩ := exists_between (max_lt h1 (by linarith : t - δ < t))
      obtain ⟨_, h3, ⟨j, rfl⟩⟩ := _root_.mem_closure_iff.1 (D.dense.2 (show m ∈ unitInterval from
        ⟨tI.1.trans ((le_max_left _ _).trans hm.1.le), hm.2.le.trans ht.2⟩)) (Ioo (max (tm A z i) (t - δ)) t) isOpen_Ioo hm
      have h4 := max_lt_iff.1 h3.1
      have h5 : pt (z j) ∈ coverIn d.u '' (joined d).occupied := by
        rw [← D.at_seed j]
        exact h2 (show tm A z j ∈ ball t δ by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [show tm A z j < t from h3.2, show t - δ < tm A z j from h4.2])
      exact lt_asymm (hocc j h5) h4.1
  -- times before the block
  obtain ⟨θ, θm, θr, θe, θl⟩ := R.clock i
  obtain ⟨σ₁, hσ₁, hσε⟩ := θl ε hε
  obtain ⟨ε₁, hε₁, L1⟩ := R.late i hσ₁
  obtain ⟨O₁, o1, o2, o3⟩ := past_near hB hε₁
  -- times after the beginning of the block
  have hK : IsClosed (A.run '' Icc (min (A.firstIn (C i) + ε) (tm A z i)) (tm A z i)) := (isCompact_Icc.image hAc).isClosed
  have hKr : f i pole ∈ (A.run '' Icc (min (A.firstIn (C i) + ε) (tm A z i)) (tm A z i))ᶜ := by
    rintro ⟨t, ht, e⟩
    exact D.root_only ⟨(lt_min (by linarith) m1).trans_le ht.1, ht.2.trans_lt m2⟩ e
  obtain ⟨⟨-, o4, -⟩, o5, -, o6⟩ := old_facts hB
  have hsub : (old d).trace ⊆ (oldBanks d).closed := by
    rw [o5.2.1]; exact fun x hx hx' => (connectedComponentIn_subset _ _ hx') hx
  have hrt : coverIn d.u (rPlus d) = f i pole := by
    have h1 := (N59_2.map_endpoints (o6.mono hsub)).2
    rw [o4] at h1
    exact h1.symm.trans hfin
  have hrm : rPlus d ∈ (old d).trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨O₂, o7, o8, o9⟩ := mem_nhdsWithin.1 ((o6.mono hsub _ hrm).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds (hrt ▸ hKr)))
  obtain ⟨y, ⟨y1, y2⟩, y3, y4, y5, v, hv, y6⟩ := back_pts hB (o1.inter o7) ⟨o2, o8⟩
  set x := coverIn d.u y with hx
  have hxO : x ∈ coverIn d.u '' (joined d).occupied := ⟨y, y3, rfl⟩
  obtain ⟨s, hs, hsI, es⟩ := o3 y y1 y4
  obtain ⟨σ, hσ, eσ⟩ := L1 s hs hsI
  rw [hP, es] at eσ
  have hσa : σ < a i := hσ.2.lt_of_ne fun e => y5 (by
    have h1 := (θr (a i) ⟨(R.aI i).1.le, le_rfl⟩).2
    rw [θe, E1] at h1
    rw [hfin, h1, ← e]; exact eσ.symm)
  have hσI : σ ∈ Icc 0 (a i) := ⟨hσ₁.1.trans hσ.1.le, hσ.2⟩
  have hpA : A.run (θ σ) = x := (θr σ hσI).2.trans eσ
  -- the visit in the block
  have hxt : x ∈ A.run '' Icc (A.firstIn (C i)) (A.lastIn (C i)) := by
    have h4 := congrArg Curve.trace (D.ib i)
    unfold Curve.inBlock at h4
    rw [N15_1.trace_part A l1 l2.le l3, N67_1Fin.trace_map' ((D.ext i).2.mono (D.rt i).tr.le), (D.rt i).tr] at h4
    rw [h4, hf]
    have h5 := (N64_5Fin.inc_embeds hB.good).2.2.2.2.2.2.2.2 hv
    refine ⟨coverOut Complex.I v, N63_7Fin.cover_out N65_2Fin.I_mem hv, ?_⟩
    rw [hx, ← y6]; exact h5.symm
  obtain ⟨p', hp', ep⟩ := hxt
  have hp'I : p' ∈ unitInterval := ⟨l1.trans hp'.1, hp'.2.trans l3⟩
  have hp'm : p' < tm A z i := not_le.1 fun h => hno p' ⟨h, hp'I.2⟩ (ep ▸ hxO)
  have hp's : A.firstIn (C i) < p' := hp'.1.lt_of_ne fun e => y5 (by rw [hfin, ← E1, e]; exact ep.symm)
  have hp'e : p' < A.firstIn (C i) + ε := not_le.1 fun h => o9 ⟨y2, y4⟩ ⟨p', ⟨(min_le_left _ _).trans h, hp'm.le⟩, ep⟩
  refine ⟨θ σ, ⟨hσε.trans (θm ⟨hσ₁.1, hσ₁.2.le⟩ hσI hσ.1), θe ▸ θm hσI ⟨(R.aI i).1.le, le_rfl⟩ hσa⟩, p', ⟨hp's, hp'e⟩, (θr σ hσI).1.1, ?_, fun t ht e => ?_⟩
  · exact congrArg N5_3Fin.toRound (hpA.trans ep.symm)
  · have h1 := N5_3Fin.injOn_toRound (hAcl _ (θr σ hσI).1) (hAcl t ⟨(D.reg i).1.1.trans ht.1, ht.2⟩) e
    exact hno t ht (h1 ▸ hpA ▸ hxO)

end IGBlueprint.Lib.N68_4Fin
