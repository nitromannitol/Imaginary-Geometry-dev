import IGBlueprint.Lib.N47_2FinEdg
import IGBlueprint.Lib.N43_4FinClk
import IGBlueprint.Lib.N60_4FinDefs

/-!
# Node 60.4: an increasing sequence of arcs with one end

* `Rides a b ψ`: the curve `a` is the last part of `b`, in the clock `ψ`.
* `glue`: simple curves `A j`, each the last part of the next, whose new parts tend to a point `p`, are the last parts of one simple curve
  from `p`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 follow part_arc)

local notation "I" => unitInterval

variable {a b c : Curve} {ψ φ : ℝ → ℝ}

/-- The curve `a` is the last part of `b`, in the clock `ψ`. -/
structure Rides (a b : Curve) (ψ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn ψ I
  cont : ContinuousOn ψ I
  one : ψ 1 = 1
  maps : MapsTo ψ I I
  run : ∀ t ∈ I, b.run (ψ t) = a.run t

namespace Rides

theorem mk' (ha : a.Simple) (hb : b.Simple) (hab : a.trace ⊆ b.trace) (ho : ∀ u ∈ I, ∀ v ∈ I, u ≤ v → b.precedes (a.run u) (a.run v))
    (hf : a.finish = b.finish) : ∃ ψ, Rides a b ψ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := follow ha hb hab ho
  exact ⟨ψ, h1, h2, hb (h3 mem1) mem1 ((h4 1 mem1).trans hf), h3, h4⟩

theorem surj (h : Rides a b ψ) {r : ℝ} (hr : r ∈ Icc (ψ 0) 1) : ∃ t ∈ I, ψ t = r :=
  intermediate_value_Icc zero_le_one h.cont (by rw [h.one]; exact hr)

theorem trace (h : Rides a b ψ) : a.trace = b.run '' Icc (ψ 0) 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨ψ t, ⟨h.mono.monotoneOn mem0 ht ht.1, (h.maps ht).2⟩, h.run t ht⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := h.surj hr
    exact h.run t ht ▸ run_mem a ht

theorem sub (h : Rides a b ψ) : a.trace ⊆ b.trace := h.trace ▸ image_mono (Icc_subset_Icc (h.maps mem0).1 le_rfl)

theorem lt (h : Rides a b ψ) : ψ 0 < 1 := h.one ▸ h.mono mem0 mem1 one_pos

theorem simple (h : Rides a b ψ) (hb : b.Simple) : a.Simple := fun u hu v hv e =>
  h.mono.injOn hu hv (hb (h.maps hu) (h.maps hv) (by rw [h.run u hu, h.run v hv, e]))

theorem finish (h : Rides a b ψ) : a.finish = b.finish := by
  show a.run 1 = b.run 1; rw [← h.run 1 mem1, h.one]

theorem comp (h : Rides a b ψ) (h' : Rides b c φ) : Rides a c (φ ∘ ψ) :=
  ⟨h'.mono.comp h.mono h.maps, h'.cont.comp h.cont h.maps, by simp [h.one, h'.one], h'.maps.comp h.maps, fun t ht => by
    rw [Function.comp_apply, h'.run _ (h.maps ht), h.run t ht]⟩

theorem part_eq (h : Rides a b ψ) (hb : b.Simple) : b.part (ψ 0) 1 = a := by
  have h1 := part_arc hb (h.maps mem0) mem1 h.lt
  refine N15_8Fin.ext_trace h1.simple (h.simple hb) (h1.start.trans (h.run 0 mem0)) ?_
  rw [N15_1.trace_part b (h.maps mem0).1 h.lt.le le_rfl, h.trace]

theorem suffix (h : Rides a b ψ) (hb : b.Simple) : a.suffixOf b := ⟨ψ 0, h.maps mem0, h.part_eq hb⟩

theorem prec (h : Rides a b ψ) (hb : b.Simple) {x y : Sph} (hx : x ∈ a.trace) (hy : y ∈ a.trace) :
    a.precedes x y ↔ b.precedes x y := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [N47_2Fin.prec_iff (h.simple hb) hu hv, ← h.run u hu, ← h.run v hv, N47_2Fin.prec_iff hb (h.maps hu) (h.maps hv),
    h.mono.le_iff_le hu hv]

end Rides

/-- A part of a simple curve up to its end. -/
theorem rides_part (hb : b.Simple) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) : ∃ ψ, Rides (b.part r 1) b ψ ∧ ψ 0 = r := by
  have hr' : r ∈ I := ⟨hr.1, hr.2.le⟩
  have h := part_arc hb hr' mem1 hr.2
  have hsub : (b.part r 1).trace ⊆ b.trace := by
    rw [N15_1.trace_part b hr.1 hr.2.le le_rfl]; exact image_mono (Icc_subset_Icc hr.1 le_rfl)
  obtain ⟨ψ, hψ⟩ := Rides.mk' h.simple hb hsub (fun u hu v hv huv => (h.prec _ (run_mem _ hu) _ (run_mem _ hv)).1
    ((N47_2Fin.prec_iff h.simple hu hv).2 huv)) h.finish
  exact ⟨ψ, hψ, hb (hψ.maps mem0) hr' ((hψ.run 0 mem0).trans h.start)⟩

/-! ### The union -/

section Glue

variable {A : ℕ → Curve} {ψ : ℕ → ℝ → ℝ}

/-- The clock of `A j` on `[-j,1]`. -/
def clk (ψ : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | j + 1, t => if -(j : ℝ) ≤ t then ψ j (clk ψ j t) else ψ j 0 * (t + j + 1)

structure Fine (g : ℝ → ℝ) (j : ℕ) : Prop where
  cont : ContinuousOn g (Icc (-(j : ℝ)) 1)
  mono : StrictMonoOn g (Icc (-(j : ℝ)) 1)
  bot : g (-(j : ℝ)) = 0
  top : g 1 = 1

theorem Fine.maps {g : ℝ → ℝ} {j : ℕ} (h : Fine g j) : MapsTo g (Icc (-(j : ℝ)) 1) I := fun t ht => by
  have hj : -(j : ℝ) ≤ 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  exact ⟨h.bot ▸ h.mono.monotoneOn ⟨le_rfl, hj⟩ ht ht.1, h.top ▸ h.mono.monotoneOn ht ⟨hj, le_rfl⟩ ht.2⟩

theorem clk_succ {j : ℕ} {t : ℝ} (h : -(j : ℝ) ≤ t) : clk ψ (j + 1) t = ψ j (clk ψ j t) := by simp [clk, h]

theorem clk_low {j : ℕ} {t : ℝ} (h : t ≤ -(j : ℝ)) (hb : clk ψ j (-(j : ℝ)) = 0) : clk ψ (j + 1) t = ψ j 0 * (t + j + 1) := by
  rcases h.lt_or_eq with h | rfl
  · simp [clk, not_le.2 h]
  · rw [clk_succ le_rfl, hb]; ring

theorem fine_clk (hψ : ∀ j, Rides (A j) (A (j + 1)) (ψ j)) (h0 : ∀ j, 0 < ψ j 0) : ∀ j, Fine (clk ψ j) j
  | 0 => ⟨continuousOn_id, strictMonoOn_id, by simp [clk], rfl⟩
  | j + 1 => by
    have ih := fine_clk hψ h0 j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hcast : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
    have hU : Icc (-((j + 1 : ℕ) : ℝ)) 1 = Icc (-((j + 1 : ℕ) : ℝ)) (-(j : ℝ)) ∪ Icc (-(j : ℝ)) 1 :=
      (Icc_union_Icc_eq_Icc (by rw [hcast]; linarith) (by linarith)).symm
    have hmid : clk ψ (j + 1) (-(j : ℝ)) = ψ j 0 := by rw [clk_succ le_rfl, ih.bot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hU]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact ContinuousOn.congr (f := fun t => ψ j 0 * (t + j + 1)) (by fun_prop) fun t ht => clk_low ht.2 ih.bot
      · exact ((hψ j).cont.comp ih.cont ih.maps).congr fun t ht => clk_succ ht.1
    · rw [hU]
      refine StrictMonoOn.union (c := -(j : ℝ)) ?_ ?_ ⟨right_mem_Icc.2 (by rw [hcast]; linarith), fun t ht => ht.2⟩
        ⟨left_mem_Icc.2 (by linarith), fun t ht => ht.1⟩
      · intro u hu v hv huv
        rw [clk_low hu.2 ih.bot, clk_low hv.2 ih.bot]
        exact mul_lt_mul_of_pos_left (by linarith) (h0 j)
      · intro u hu v hv huv
        rw [clk_succ hu.1, clk_succ hv.1]
        exact (hψ j).mono (ih.maps hu) (ih.maps hv) (ih.mono hu hv huv)
    · rw [clk_low (by rw [hcast]; linarith) ih.bot, hcast]; ring
    · rw [clk_succ (by linarith), ih.top, (hψ j).one]

/-- **The union of the arcs.** -/
theorem glue {p : Sph} (hA : ∀ j, (A j).Simple) (hψ : ∀ j, Rides (A j) (A (j + 1)) (ψ j)) (h0 : ∀ j, 0 < ψ j 0)
    (hp : ∀ j, p ∉ (A j).trace) (hO : ∀ O : Set Sph, IsOpen O → p ∈ O → ∃ j, ∀ m, (A m).trace ⊆ (A j).trace ∪ O) :
    ∃ Z : Curve, Z.Simple ∧ Z.start = p ∧ Z.finish = (A 0).finish ∧ (∀ j, ∃ ρ, Rides (A j) Z ρ) ∧
      ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ j, Z.run '' Icc θ 1 ⊆ (A j).trace := by
  have hf := fine_clk hψ h0
  -- the common value
  have hstep : ∀ j k : ℕ, ∀ t ∈ Icc (-(j : ℝ)) 1, (A (j + k)).run (clk ψ (j + k) t) = (A j).run (clk ψ j t) := by
    intro j k t ht
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 : t ∈ Icc (-((j + k : ℕ) : ℝ)) 1 := ⟨by push_cast; linarith [ht.1, Nat.cast_nonneg (α := ℝ) k], ht.2⟩
      rw [← ih, ← add_assoc, clk_succ h1.1, (hψ (j + k)).run _ ((hf _).maps h1)]
  set Γ : ℝ → Sph := fun t => (A ⌈-t⌉₊).run (clk ψ ⌈-t⌉₊ t) with hΓ
  have hval : ∀ j : ℕ, ∀ t ∈ Icc (-(j : ℝ)) 1, Γ t = (A j).run (clk ψ j t) := fun j t ht => by
    have h1 : ⌈-t⌉₊ ≤ j := Nat.ceil_le.2 (by linarith [ht.1])
    have h2 := hstep ⌈-t⌉₊ (j - ⌈-t⌉₊) t ⟨by linarith [Nat.le_ceil (-t)], ht.2⟩
    rw [Nat.add_sub_cancel' h1] at h2
    exact h2.symm
  have hinj : InjOn Γ (Iic 1) := fun u hu v hv e => by
    obtain ⟨j, hj⟩ := exists_nat_ge (max (-u) (-v))
    have mu : u ∈ Icc (-(j : ℝ)) 1 := ⟨by linarith [le_max_left (-u) (-v)], hu⟩
    have mv : v ∈ Icc (-(j : ℝ)) 1 := ⟨by linarith [le_max_right (-u) (-v)], hv⟩
    rw [hval j u mu, hval j v mv] at e
    exact (hf j).mono.injOn mu mv (hA j ((hf j).maps mu) ((hf j).maps mv) e)
  have hcont : ∀ j : ℕ, ContinuousOn Γ (Icc (-(j : ℝ)) 1) := fun j =>
    ((N17_2Window.continuous_run (A j)).comp_continuousOn (hf j).cont).congr (hval j)
  have himg : ∀ j : ℕ, ∀ t ∈ Icc (-(j : ℝ)) 1, Γ '' Icc t 1 = (A j).run '' Icc (clk ψ j t) 1 := fun j t ht => by
    have h1 : clk ψ j '' Icc t 1 = Icc (clk ψ j t) 1 := by
      have hsub : Icc t 1 ⊆ Icc (-(j : ℝ)) 1 := Icc_subset_Icc ht.1 le_rfl
      refine Subset.antisymm ?_ fun r hr => intermediate_value_Icc ht.2 ((hf j).cont.mono hsub) (by rw [(hf j).top]; exact hr)
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨(hf j).mono.monotoneOn ht (hsub hr) hr.1, ((hf j).maps (hsub hr)).2⟩
    rw [← h1, image_image]
    exact image_congr fun r hr => hval j r ⟨ht.1.trans hr.1, hr.2⟩
  have hwhole : ∀ j : ℕ, Γ '' Icc (-(j : ℝ)) 1 = (A j).trace := fun j => by
    rw [himg j _ ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩, (hf j).bot]; rfl
  -- the clock on `[0,1]`
  set g : ℝ → ℝ := fun x => 2 - x⁻¹ with hg
  have hg1 : ∀ x ∈ Ioc (0 : ℝ) 1, g x ∈ Iic 1 := fun x hx => by
    have := (one_le_inv₀ hx.1).2 hx.2
    show 2 - x⁻¹ ≤ 1; linarith
  have hgm : ∀ x, 0 < x → ∀ y, x < y → g x < g y := fun x hx y hxy => by
    have := inv_strictAnti₀ hx hxy
    show 2 - x⁻¹ < 2 - y⁻¹; linarith
  set γ : ℝ → Sph := fun x => if x ≤ 0 then p else Γ (g x) with hγ
  have hγ0 : γ 0 = p := by simp [hγ]
  have hγs : ∀ x, 0 < x → γ x = Γ (g x) := fun x hx => by simp [hγ, not_le.2 hx]
  have hΓp : ∀ t ≤ 1, Γ t ≠ p := fun t ht e => by
    obtain ⟨j, hj⟩ := exists_nat_ge (-t)
    exact hp j (hwhole j ▸ e ▸ mem_image_of_mem Γ ⟨by linarith, ht⟩)
  have hγi : InjOn γ I := fun u hu v hv e => by
    rcases hu.1.eq_or_lt with h | h <;> rcases hv.1.eq_or_lt with h' | h'
    · rw [← h, ← h']
    · subst h; rw [hγ0, hγs v h'] at e; exact absurd e.symm (hΓp _ (hg1 v ⟨h', hv.2⟩))
    · subst h'; rw [hγ0, hγs u h] at e; exact absurd e (hΓp _ (hg1 u ⟨h, hu.2⟩))
    · rw [hγs u h, hγs v h'] at e
      have h1 : 2 - u⁻¹ = 2 - v⁻¹ := hinj (hg1 u ⟨h, hu.2⟩) (hg1 v ⟨h', hv.2⟩) e
      exact inv_injective (by linarith)
  have hγc : ContinuousOn γ I := by
    intro x hx
    rcases hx.1.eq_or_lt with h | h
    · subst h
      show Tendsto γ (𝓝[I] 0) (𝓝 (γ 0))
      rw [hγ0, (nhds_basis_opens p).tendsto_right_iff]
      rintro O ⟨hpO, hOo⟩
      obtain ⟨j, hj⟩ := hO O hOo hpO
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hb : (0 : ℝ) < ((j : ℝ) + 2)⁻¹ := by positivity
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with x hx1 hx2
      rcases hx2.1.eq_or_lt with h | h
      · rw [← h, hγ0]; exact hpO
      · rw [hγs x h]
        have h1 : (j : ℝ) + 2 < x⁻¹ := (lt_inv_comm₀ h (by positivity)).1 hx1
        have h2 : g x < -(j : ℝ) := by show 2 - x⁻¹ < _; linarith
        have h3 : g x ≤ 1 := hg1 x ⟨h, hx2.2⟩
        obtain ⟨m, hm⟩ := exists_nat_ge (-g x)
        have h4 : Γ (g x) ∈ (A m).trace := hwhole m ▸ mem_image_of_mem Γ ⟨by linarith, h3⟩
        refine (hj m h4).resolve_left fun h5 => ?_
        rw [← hwhole j] at h5
        obtain ⟨t, ht, e⟩ := h5
        exact (hinj ht.2 h3 e ▸ ht.1).not_gt h2
    · obtain ⟨j, hj⟩ := exists_nat_gt (-g x)
      have h1 : ContinuousWithinAt (fun y => Γ (g y)) I x := by
        have h2 : ContinuousWithinAt Γ (Icc (-(j : ℝ)) 1) (g x) := hcont j _ ⟨by linarith, hg1 x ⟨h, hx.2⟩⟩
        have h3 : ContinuousAt g x := continuousAt_const.sub (continuousAt_inv₀ h.ne')
        refine Tendsto.comp h2 (tendsto_nhdsWithin_iff.2 ⟨h3.mono_left nhdsWithin_le_nhds, ?_⟩)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (h3.eventually (lt_mem_nhds (show -(j : ℝ) < g x by linarith))),
          self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y h4 h5 h6
        exact ⟨h4.le, hg1 y ⟨h6, h5.2⟩⟩
      refine h1.congr_of_eventuallyEq ?_ (hγs x h)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y h6
      exact hγs y h6
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj hγc hγi
  have hZs := hφ.simple hγi
  have hfin : (Curve.ofFun γ).finish = (A 0).finish := by
    have e1 : (Curve.ofFun γ).run (φ 1) = Γ (g 1) := by rw [hφ.run 1 mem1, hγs 1 one_pos]
    have e2 : g 1 = 1 := by show 2 - (1 : ℝ)⁻¹ = 1; norm_num
    have e3 := hval 0 1 ⟨by simp, le_rfl⟩
    rw [e2, e3, hφ.one] at e1
    exact e1
  have hend : ∀ j, (A j).finish = (A 0).finish := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [← ih, (hψ j).finish]
  have himγ : ∀ x ∈ Ioc (0 : ℝ) 1, (Curve.ofFun γ).run '' Icc (φ x) 1 = Γ '' Icc (g x) 1 := fun x hx => by
    have h1 := hφ.image hx.1.le hx.2 le_rfl
    rw [hφ.one] at h1
    rw [h1]
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      have hy0 := hx.1.trans_le hy.1
      refine ⟨g y, ⟨?_, hg1 y ⟨hy0, hy.2⟩⟩, (hγs y hy0).symm⟩
      rcases hy.1.eq_or_lt with h | h
      · rw [h]
      · exact (hgm x hx.1 y h).le
    · rintro _ ⟨t, ht, rfl⟩
      have hxi : 0 < x⁻¹ := inv_pos.2 hx.1
      have h2 : 0 < 2 - t := by linarith [show t ≤ 1 from ht.2]
      have h3 : 2 - t ≤ x⁻¹ := by have : 2 - x⁻¹ ≤ t := ht.1; linarith
      refine ⟨(2 - t)⁻¹, ⟨?_, inv_le_one_of_one_le₀ (by linarith [show t ≤ 1 from ht.2])⟩, ?_⟩
      · rw [le_inv_comm₀ hx.1 h2]; exact h3
      · rw [hγs _ (inv_pos.2 h2)]; congr 1; show 2 - (2 - t)⁻¹⁻¹ = t; rw [inv_inv]; ring
  refine ⟨Curve.ofFun γ, hZs, ?_, hfin, fun j => ?_, fun θ hθ => ?_⟩
  · show (Curve.ofFun γ).run 0 = p
    rw [← hφ.zero, hφ.run 0 mem0, hγ0]
  · have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    set x : ℝ := ((j : ℝ) + 2)⁻¹ with hx
    have hx0 : x ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have hgx : g x = -(j : ℝ) := by show 2 - x⁻¹ = _; rw [hx, inv_inv]; ring
    have hφx : φ x ∈ Ico (0 : ℝ) 1 := by
      refine ⟨(hφ.mem ⟨hx0.1.le, hx0.2⟩).1, ?_⟩
      rw [← hφ.one]
      exact hφ.strict hγi ⟨hx0.1.le, hx0.2⟩ mem1 (inv_lt_one_of_one_lt₀ (by linarith))
    obtain ⟨ρ, hρ, hρ0⟩ := rides_part hZs hφx
    have : (Curve.ofFun γ).part (φ x) 1 = A j := by
      have hpa := part_arc hZs ⟨hφx.1, hφx.2.le⟩ mem1 hφx.2
      refine N15_8Fin.ext_trace hpa.simple (hA j) ?_ ?_
      · rw [hpa.start, hφ.run x ⟨hx0.1.le, hx0.2⟩, hγs x hx0.1, hgx, hval j _ ⟨le_rfl, by linarith⟩, (hf j).bot]; rfl
      · rw [N15_1.trace_part _ hφx.1 hφx.2.le le_rfl, himγ x hx0, hgx, hwhole j]
    exact ⟨ρ, this ▸ hρ⟩
  · obtain ⟨x, hx, rfl⟩ := hφ.surj ⟨hθ.1.le, hθ.2.le⟩
    have hx0 : 0 < x := hx.1.lt_of_ne fun e => by rw [← e, hφ.zero] at hθ; exact lt_irrefl _ hθ.1
    obtain ⟨j, hj⟩ := exists_nat_ge (-g x)
    refine ⟨j, ?_⟩
    rw [himγ x ⟨hx0, hx.2⟩, ← hwhole j]
    exact image_mono (Icc_subset_Icc (by linarith) le_rfl)

end Glue

end IGBlueprint.Lib.N60_4Fin
