import IGBlueprint.Lib.N11_4TfaPth
import IGBlueprint.Lib.N10_9CtFinFlat

/-! # Node 11.4, the third gate: a flank along the wall

If a flank lies on the wall up to the level `20L`, it runs along it once and does not come back (`Wall.mono`, `Wall.gone`). So it is a strand
(`wall_strand`) with the cut at the level `0`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local notation "I" => unitInterval

/-- The rays seen from the end. -/
theorem turn_ray (e : End) (t : Side) : ∃ t' : Side, ∀ p ∈ closure t.physicalRay, e.turn p ∈ closure t'.physicalRay := by
  cases e
  · exact ⟨t, fun p hp => hp⟩
  · exact ⟨t.opp, fun p hp => N10_9Fin.ex_clos t ▸ mem_image_of_mem _ hp⟩

/-- On a ray the level fixes the point. -/
theorem ray_inj {J : Junction} {t : Side} {p q : Sph} (hp : p ∈ closure t.physicalRay) (hq : q ∈ closure t.physicalRay) (fp : p ≠ farPt J)
    (fq : q ≠ farPt J) (h : rad J p = rad J q) : p = q := by
  obtain ⟨t', ht⟩ := turn_ray J.e t
  have form : ∀ r ∈ closure t.physicalRay, r ≠ farPt J → J.e.turn r = realPt (t'.sign * rad J r) := by
    intro r hr fr
    have h1 := turn_pt J fr
    rcases N14_1.closure_physicalRay t' (ht r hr) with h2 | ⟨x, hx, h2⟩
    · exact absurd ((turn_pole_iff J).1 h2) fr
    · have h3 : value (J.e.turn r) = (x : ℂ) := by rw [← h2]; rfl
      have h4 : rad J r = |x| := by unfold rad; rw [h3, Complex.norm_real, Real.norm_eq_abs]
      have hx' : 0 ≤ t'.sign * x := hx
      rw [← h2, h4]
      congr 1
      cases t'
      · simp only [Side.sign] at hx' ⊢
        rw [abs_of_nonpos (by linarith)]; ring
      · simp only [Side.sign] at hx' ⊢
        rw [abs_of_nonneg (by linarith)]; ring
  exact turn_inj J.e (by rw [form p hp fp, form q hq fq, h])

/-- A path from the end which lies on a ray up to the level `20L`. -/
structure Wall (J : Junction) (t : Side) (F : ℝ → Sph) (τ : ℝ) : Prop where
  pos : 0 < J.L
  cont : ContinuousOn F I
  inj : InjOn F I
  half : ∀ u ∈ I, F u ∈ closure half
  start : F 0 = endPt J
  fin : F 1 = farPt J
  τI : τ ∈ I
  reach : ∀ u ∈ Ico 0 τ, F u ∈ lev J 20
  top : F τ ∈ extendedLevel J.e (-(20 * J.L))
  ray : ∀ u ∈ I, F u ∈ lev J 20 → F u ∈ closure t.physicalRay

theorem rad_end (J : Junction) : rad J (endPt J) = 0 := by
  unfold rad endPt; rw [turn_turn]; exact norm_zero

namespace Wall

variable {J : Junction} {t : Side} {F : ℝ → Sph} {τ : ℝ} (W : Wall J t F τ)
include W

theorem radτ : rad J (F τ) = Real.exp (20 * J.L) := ((mem_level J).1 W.top).2

theorem τ0 : 0 < τ := W.τI.1.lt_of_ne fun h => by
  have h1 := W.radτ
  rw [← h, W.start, rad_end] at h1
  exact (Real.exp_pos _).ne h1

theorem cap {u : ℝ} (hu : u ∈ Icc 0 τ) : F u ∈ cap J 20 := by
  rcases hu.2.eq_or_lt with rfl | h
  · exact ⟨((mem_level J).1 W.top).1, W.radτ.le⟩
  · exact lev_cap J _ (W.reach u ⟨hu.1, h⟩)

theorem on_ray {u : ℝ} (hu : u ∈ Icc 0 τ) : F u ∈ closure t.physicalRay := by
  have hs : ∀ v ∈ Ico 0 τ, F v ∈ closure t.physicalRay := fun v hv => W.ray v ⟨hv.1, hv.2.le.trans W.τI.2⟩ (W.reach v hv)
  rcases hu.2.eq_or_lt with rfl | h
  · have hw : ContinuousWithinAt F (Ico 0 u) u := (W.cont u W.τI).mono fun v hv => ⟨hv.1, hv.2.le.trans W.τI.2⟩
    have hs' : F '' Ico 0 u ⊆ closure t.physicalRay := by rintro _ ⟨v, hv, rfl⟩; exact hs v hv
    refine closure_minimal hs' isClosed_closure (hw.mem_closure_image ?_)
    rw [closure_Ico W.τ0.ne]; exact ⟨hu.1, le_rfl⟩
  · exact hs u ⟨hu.1, h⟩

theorem rad_cont : ContinuousOn (fun u => rad J (F u)) (Icc 0 τ) :=
  (N11_4Tfa.rad_cont J).comp (W.cont.mono (Icc_subset_Icc_right W.τI.2)) fun _ hu => (W.cap hu).1

/-- **The flank runs along the wall once.** -/
theorem mono : StrictMonoOn (fun u => rad J (F u)) (Icc 0 τ) := by
  have hi : InjOn (fun u => rad J (F u)) (Icc 0 τ) := fun u hu v hv h =>
    W.inj ⟨hu.1, hu.2.trans W.τI.2⟩ ⟨hv.1, hv.2.trans W.τI.2⟩ (ray_inj (W.on_ray hu) (W.on_ray hv) (W.cap hu).1 (W.cap hv).1 h)
  refine ContinuousOn.strictMonoOn_of_injOn_Icc W.τ0.le ?_ W.rad_cont hi
  show rad J (F 0) ≤ rad J (F τ)
  rw [W.start, rad_end, W.radτ]; exact (Real.exp_pos _).le

theorem val {y : ℝ} (hy : y ∈ Icc 0 (Real.exp (20 * J.L))) : ∃ u ∈ Icc 0 τ, rad J (F u) = y := by
  have h := intermediate_value_Icc W.τ0.le W.rad_cont
  exact h ⟨by show rad J (F 0) ≤ y; rw [W.start, rad_end]; exact hy.1, by show y ≤ rad J (F τ); rw [W.radτ]; exact hy.2⟩

/-- **It does not come back.** -/
theorem gone {u : ℝ} (hu : u ∈ I) (h : τ ≤ u) : F u ∉ lev J 20 := by
  intro k
  have k' := (mem_lev J).1 k
  obtain ⟨v, hv, e⟩ := W.val ⟨norm_nonneg _, k'.2.le⟩
  have h1 : F v = F u := ray_inj (W.on_ray hv) (W.ray u hu k) (W.cap hv).1 k'.1 e
  have h2 := W.inj ⟨hv.1, hv.2.trans W.τI.2⟩ hu h1
  have h3 : u = τ := le_antisymm (h2 ▸ hv.2) h
  rw [h3, W.radτ] at k'
  exact lt_irrefl _ k'.2

theorem lev_iff {a u : ℝ} (hu : u ∈ Icc 0 τ) : F u ∈ lev J a ↔ rad J (F u) < Real.exp (a * J.L) :=
  ⟨fun h => ((mem_lev J).1 h).2, fun h => (mem_lev J).2 ⟨(W.cap hu).1, h⟩⟩

/-- **A flank along the wall is a strand.** -/
theorem strand {ε : ℝ} (hε : ∀ p ∈ N11_4Tfa.cap J 20 \ lev J 11, ∀ q ∈ N11_4Tfa.cap J 8, 2 * ε ≤ rdist J p q) : ∃ s, s < τ ∧ rad J (F s) = 1 ∧
    Strand J (closure t.physicalRay ∩ closure (lev J 0)) (closure t.physicalRay ∩ (N11_4Tfa.cap J 20 \ lev J 0)) ε F s τ τ := by
  have hL := W.pos
  have h20 : (1 : ℝ) < Real.exp (20 * J.L) := Real.one_lt_exp_iff.2 (by linarith)
  obtain ⟨s, hs, e⟩ := W.val ⟨zero_le_one, h20.le⟩
  have hsτ : s < τ := hs.2.lt_of_ne fun h => by rw [h, W.radτ] at e; exact h20.ne' e
  have hs0 : 0 < s := hs.1.lt_of_ne fun h => by rw [← h, W.start, rad_end] at e; exact zero_ne_one e
  have e0 : Real.exp (0 * J.L) = 1 := by rw [zero_mul, Real.exp_zero]
  have h0 : ∀ u ∈ Ico 0 s, F u ∈ lev J 0 := fun u hu => by
    rw [W.lev_iff ⟨hu.1, hu.2.le.trans hs.2⟩, e0, ← e]
    exact W.mono ⟨hu.1, hu.2.le.trans hs.2⟩ hs hu.2
  have far : ∀ u ∈ I, τ ≤ u → ∀ a ≤ 20, F u ∉ lev J a := fun u hu h a ha k => W.gone hu h (lev_mono hL ha k)
  have monoL : ∀ {a u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ τ → F u ∉ lev J a → F v ∉ lev J a := fun {a u v} hu huv hv h k => h (by
    rw [W.lev_iff ⟨hu, huv.trans hv⟩]
    rw [W.lev_iff ⟨hu.trans huv, hv⟩] at k
    exact (W.mono.monotoneOn ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ huv).trans_lt k)
  refine ⟨s, hsτ, e, ⟨W.cont, W.inj, W.half, W.start, W.fin, hs.1, hs.2, le_rfl, W.τI.2, W.reach, W.top, fun u hu => ⟨W.on_ray ⟨hu.1, hu.2.trans hs.2⟩, ?_⟩,
    fun u hu _ => ⟨W.on_ray ⟨hs.1.trans hu.1, hu.2⟩, W.cap ⟨hs.1.trans hu.1, hu.2⟩, ?_⟩, fun u hu => far u ⟨W.τI.1.trans hu.1, hu.2⟩ hu.1 15 (by norm_num),
    W.gone W.τI le_rfl, fun u hu v hv huv h => ?_, fun a b c ha hab hbc hc h8 h11 h20 => hε _ ⟨h20, ?_⟩ _ h8⟩⟩
  · rcases hu.2.eq_or_lt with rfl | h
    · have hw : ContinuousWithinAt F (Ico 0 u) u := (W.cont u ⟨hu.1, hs.2.trans W.τI.2⟩).mono fun v hv => ⟨hv.1, hv.2.le.trans (hs.2.trans W.τI.2)⟩
      have hs' : F '' Ico 0 u ⊆ lev J 0 := by rintro _ ⟨v, hv, rfl⟩; exact h0 v hv
      refine closure_mono hs' (hw.mem_closure_image ?_)
      rw [closure_Ico hs0.ne]; exact ⟨hu.1, le_rfl⟩
    · exact subset_closure (h0 u ⟨hu.1, h⟩)
  · refine monoL hs.1 hu.1 hu.2 fun k => ?_
    rw [W.lev_iff hs, e0, e] at k
    exact lt_irrefl _ k
  · rcases le_total τ v with h1 | h1
    · exact far v hv h1 6 (by norm_num)
    · exact fun k => monoL hu.1 huv h1 h (lev_mono hL (by norm_num) k)
  · exact monoL (hs.1.trans (ha.trans hab)) hbc hc h11

end Wall

end IGBlueprint.Lib.N11_4Tfa
