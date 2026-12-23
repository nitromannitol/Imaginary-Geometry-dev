import IGBlueprint.Lib.N63_3FinJCon
import IGBlueprint.Lib.N63_3FinBCrv

/-!
# Node 63.3: the completion near a joint is a piece of a boundary line

`cpy_arc`: a copy is the arc of the completion on its time. `Hos.mov`: the completion rests on no interval after the landing. `joint_agr`: if the end of one arc
of `f` and the beginning of the next one are together a part of the curve of `g`, then near the common time `f` runs through `g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N60_4Fin (join_adj)
open IGBlueprint.Lib.N63_6Fin (cpy)

/-- **A copy is an arc of the completion.** -/
theorem cpy_arc {a : Arrival} (R : Rep a) {i : ℕ} (hi : i ≤ a.turns) : cpy a i = arc (zr a) (i + 1) (i + 2) := by
  have e1 : cpy a i = Curve.ofFun fun r => nmap a i ((nrun a i).run r) := cpy_eq R.slit (R.sub i hi)
  rw [e1]
  refine N1_2.ofFun_congr fun r hr => ?_
  rw [R.on_cop hi ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩]
  congr 2; ring

section Joint

variable {f g : ℝ → Sph} {a m b : ℝ}

/-- An arc without rest is not constant. -/
theorem arc_ne (hab : a < b) (hf : ContinuousOn f (Icc a b)) (mf : Mov f a b) (g : ℝ → Sph) (p : ℝ) : arc f a b ≠ arc g p p := fun h => by
  obtain ⟨κ, hκ⟩ := run_agr hab hf mf
  obtain ⟨r, hr, hne⟩ := mf a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab
  have hc : arc g p p = Curve.const (g p) := by
    show Curve.ofFun _ = Curve.ofFun _
    exact N1_2.ofFun_congr fun t _ => by rw [sub_self, zero_mul, add_zero]
  have h1 : ∀ r ∈ Icc a b, f r ∈ ({g p} : Set Sph) := fun r hr => by
    rw [hκ.eq r hr, ← N40_4Fin.const_trace, ← hc, ← h]
    exact ⟨κ r, hκ.maps hab.le hr, rfl⟩
  exact hne ((h1 r hr).trans (h1 a ⟨le_rfl, hab.le⟩).symm)

/-- **Two arcs through a joint.** -/
theorem joint_agr (ham : a < m) (hmb : m < b) (hf : ContinuousOn f (Icc a b)) (mf : Mov f a b) (hg : ContinuousOn g (Icc 0 1)) (mg : Mov g 0 1) {t v : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : (((arc f a m).part t 1).join ((arc f m b).part 0 v)).subarc (arc g 0 1)) :
    ∃ T₀ < m, ∃ T₁ > m, ∃ p q φ, 0 ≤ p ∧ q ≤ 1 ∧ Agr f g T₀ T₁ p q φ := by
  have hab := ham.trans hmb
  have s1 : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hmb.le
  have s2 : Icc m b ⊆ Icc a b := Icc_subset_Icc ham.le le_rfl
  obtain ⟨κ₁, h1⟩ := run_agr ham (hf.mono s1) (mf.part le_rfl hmb.le)
  obtain ⟨κ₂, h2⟩ := run_agr hmb (hf.mono s2) (mf.part ham.le le_rfl)
  obtain ⟨κ, h3⟩ := run_agr hab hf mf
  obtain ⟨T₀, hT₀, e₀⟩ := h1.onto ham.le (Ioo_subset_Icc_self ht)
  obtain ⟨T₁, hT₁, e₁⟩ := h2.onto hmb.le (Ioo_subset_Icc_self hv)
  have l₀ : T₀ < m := lt_of_le_of_ne hT₀.2 fun e => by rw [e, h1.hi] at e₀; exact ht.2.ne e₀.symm
  have l₁ : m < T₁ := lt_of_le_of_ne hT₁.1 fun e => by rw [← e, h2.lo] at e₁; exact hv.1.ne e₁
  have a₀ := h1.part hT₀.1 le_rfl
  rw [e₀, h1.hi] at a₀
  have a₁ := h2.part le_rfl hT₁.2
  rw [h2.lo, e₁] at a₁
  rw [arc_part l₀.le a₀, arc_part l₁.le a₁, ← arc_part l₀.le (h3.part hT₀.1 hmb.le), ← arc_part l₁.le (h3.part ham.le hT₁.2),
    join_adj _ (h3.mono.monotoneOn ⟨hT₀.1, hT₀.2.trans hmb.le⟩ ⟨ham.le, hmb.le⟩ l₀.le) (h3.mono.monotoneOn ⟨ham.le, hmb.le⟩ ⟨ham.le.trans hT₁.1, hT₁.2⟩ l₁.le),
    arc_part (l₀.trans l₁).le (h3.part hT₀.1 hT₁.2)] at h
  obtain ⟨p, hp, q, hq, e⟩ := h
  obtain ⟨χ, h4⟩ := run_agr one_pos hg mg
  obtain ⟨p', hp', e₂⟩ := h4.onto zero_le_one hp
  obtain ⟨q', hq', e₃⟩ := h4.onto zero_le_one (show q ∈ Icc (0 : ℝ) 1 from ⟨hp.1.trans hq.1, hq.2⟩)
  have hle : p' ≤ q' := by
    by_contra hn
    have := h4.mono hq' hp' (not_le.1 hn)
    rw [e₂, e₃] at this; exact absurd hq.1 (not_le.2 this)
  have a₂ := h4.part hp'.1 hq'.2
  rw [e₂, e₃] at a₂
  rw [arc_part hle a₂] at e
  have hs : Icc T₀ T₁ ⊆ Icc a b := Icc_subset_Icc hT₀.1 hT₁.2
  have mf' := mf.part hT₀.1 hT₁.2
  have hlt : p' < q' := lt_of_le_of_ne hle fun he => by
    rw [he] at e; exact arc_ne (l₀.trans l₁) (hf.mono hs) mf' g q' e.symm
  obtain ⟨φ, H⟩ := agr_of_arc (l₀.trans l₁) hlt (hf.mono hs) (hg.mono (Icc_subset_Icc hp'.1 hq'.2)) mf' (mg.part hp'.1 hq'.2) e.symm
  exact ⟨T₀, l₀, T₁, l₁, p', q', φ, hp'.1, hq'.2, H⟩

end Joint

/-- **The completion rests on no interval after the landing.** -/
theorem Hos.mov {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s) : Mov (zr (arr d u s)) 1 (ze (arr d u s)) := by
  intro T hT T' hT' hTT
  obtain ⟨j, hj, r, hr, e⟩ : ∃ j ≤ (arr d u s).turns, ∃ r ∈ Ico (0 : ℝ) 1, T = j + 1 + r := by
    have h2 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT.1)
    have h3 := Nat.floor_le (zero_le_one.trans hT.1)
    have h4 := Nat.lt_floor_add_one T
    obtain ⟨j, hj⟩ : ∃ j, ⌊T⌋₊ = j + 1 := ⟨⌊T⌋₊ - 1, by omega⟩
    rw [hj] at h3 h4; push_cast at h3 h4
    have h5 : (j : ℝ) < (((arr d u s).turns + 1 : ℕ) : ℝ) := by have := hT'.2; unfold ze at this; push_cast; linarith
    exact ⟨j, by have : j < (arr d u s).turns + 1 := by exact_mod_cast h5
                 omega, T - (j + 1), ⟨by linarith, by linarith⟩, by ring⟩
  obtain ⟨X, H⟩ := h.lan.str j hj
  set t' := min (T' - (j + 1)) ((r + 1) / 2) with ht'
  have h2 : r < t' := lt_min (by linarith) (by linarith [hr.2])
  have h3 : t' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hr.2])
  obtain ⟨q, hq, hq'⟩ := H.good.leaves r t' hr.1 h2 h3
  -- a second time in the open half-plane
  have h4 : ∀ᶠ p in 𝓝 q, X.path.run p ∈ half := (N17_2Window.continuous_run X.path).continuousAt.eventually (N36_2Fin.open_half.mem_nhds hq')
  obtain ⟨p, ⟨hp', hp⟩, hpq⟩ := ((h4.and (Ioo_mem_nhds hq.1 hq.2)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : {q}ᶜ ∈ 𝓝[≠] q)).exists
  have h5 := min_le_left (T' - (j + 1 : ℝ)) ((r + 1) / 2)
  have hz : ∀ p ∈ Ioo r t', zr (arr d u s) (j + 1 + p) = nmap (arr d u s) j (X.path.run p) := fun p hp => by
    rw [zr_cop _ j ⟨hr.1.trans_lt hp.1, (hp.2.trans h3).le⟩, H.path]
  have hmem : ∀ p ∈ Ioo r t', (j + 1 + p : ℝ) ∈ Icc T T' := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  by_contra hn
  push Not at hn
  have h6 := (hn _ (hmem p hp)).trans (hn _ (hmem q hq)).symm
  rw [hz p hp, hz q hq] at h6
  have h7 := h.inj j hp' hq' (congrArg d.outC h6)
  exact hpq (H.good.inj ⟨hr.1.trans hp.1.le, hp.2.trans h3⟩ ⟨hr.1.trans hq.1.le, hq.2.trans h3⟩ h7)

/-- A moved simple curve rests on no interval. -/
theorem trn_mov {c : Curve} (hc : InjOn c.run (Ico 0 1)) (y : ℂ) : Mov (fun t => translate y (c.run t)) 0 1 := by
  intro p hp q hq hpq
  refine ⟨(p + q) / 2, ⟨by linarith, by linarith⟩, fun e => ?_⟩
  have h1 := congrArg (translate (-y)) e
  simp only [N62_6Fin.trn_back] at h1
  have := hc ⟨by linarith [hp.1], by linarith [hq.2]⟩ ⟨hp.1, hpq.trans_le hq.2⟩ h1
  linarith

theorem map_arc01 (c : Curve) (F : SphereMap) : c.map F = arc (fun t => F (c.run t)) 0 1 := by
  show Curve.ofFun _ = Curve.ofFun _
  exact N1_2.ofFun_congr fun t _ => by rw [sub_zero, one_mul, zero_add]; rfl

end IGBlueprint.Lib.N63_3Fin
