import IGBlueprint.Lib.N43_3FinRstCut
import IGBlueprint.Lib.N31_5FinCoE

/-!
# Node 43.3, the restart: the sides of the slit on the banks of the ray

`side_frm`: near every point of the open left (right) side of the slit the chart is read on the left (right) bank of a past of
the ray. `side_near`: the integer there, in terms of the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real unitInterval

namespace IGBlueprint.Lib.N43_3Fin.Rst

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N29_8Fin (NearId SecArg Tq Edge)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N27_1Fin (Lb Rb Bk Loc Ar hdk Times Reads)
local notation "QH" => QuantumZipper.H

variable {l : ArmSlit} {c : Curve} {z : ℂ} {γ : Ray} {x : ℝ} {τ : ℝ → ℝ} {F gL ζ : ℂ → ℂ} {Z : ℝ → ℝ} {e : PlaneRay}
  {q a b : ℝ} {d : Side} {Λ : ℂ × ℂ → ℝ}

theorem Frm.sub (h : Frm F z e q a b gL ζ Z) {a' b' : ℝ} (hs : Ioo a' b' ⊆ Ioo a b) : Frm F z e q a' b' gL ζ Z :=
  ⟨h.gd, h.ge, h.zd, h.zm, h.zi, h.eq, ⟨fun x hx => h.edge.lim x (hs hx), h.edge.cont.mono hs, h.edge.mono.mono hs,
    fun x hx => h.edge.onto x (hs hx), fun x hx => h.edge.slope x (hs hx)⟩, fun t ht => h.val t (hs ht)⟩

/-- The open side `d` of the slit. -/
def sideInt (l : ArmSlit) (d : Side) : Set ℝ := d.select (Ioo l.seed l.other) (Ioo 0 l.seed)

theorem Cut.side_sub (hC : Cut l z γ x τ) {t : ℝ} (ht : t ∈ sideInt l d) : t ∈ Ioo 0 l.other ∧ t ≠ l.seed := by
  have h1 := hC.seed_pos
  have h2 := hC.seed_lt
  cases d
  · have ht' : t ∈ Ioo l.seed l.other := ht
    exact ⟨⟨h1.trans ht'.1, ht'.2⟩, ht'.1.ne'⟩
  · have ht' : t ∈ Ioo 0 l.seed := ht
    exact ⟨⟨ht'.1, ht'.2.trans h2⟩, ht'.2.ne⟩

/-- A rational live time after two given ones. -/
theorem exists_rat (hr : Run z γ c x) {r s : ℝ} (h1 : r ∈ Alive (around hWin z) γ) (h2 : s ∈ Alive (around hWin z) γ) :
    ∃ q : ℚ, (q : ℝ) ∈ Alive (around hWin z) γ ∧ r < q ∧ s < q := by
  have hP := path_of_fine hr.fine
  have hm : max r s ∈ Alive (around hWin z) γ := by rcases max_choice r s with h | h <;> rw [h] <;> assumption
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hP.op _ hm
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max r s < max r s + ε by linarith)
  refine ⟨q, h3 ?_, (le_max_left _ _).trans_lt hq1, (le_max_right _ _).trans_lt hq1⟩
  rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- The position of the ray on the plane ray. -/
theorem pos_plane (hr : Run z γ c x) (he : Fine e) (hR : Reads hWin z γ e q) {t : ℝ} (ht : t ≤ q) :
    N43_1Fin.pos hWin z γ t = e.η t + z := by
  rw [← hR.pos (k := 0) (θ := 0) he ht, N43_1Fin.ray_pos_eq hr.fine (hR.low (k := 0) (θ := 0) ht)]

theorem Cut.off_trace (hC : Cut l z γ x τ) (hr : Run z γ c x) (he : Fine e) (hR : Reads hWin z γ e q) :
    ∀ y ∈ QH, localCoord l.f y - z ∉ e.trace q := fun y hy h => by
  rcases (trace_sub hr he hR).1 h with h | ⟨t, ht, h⟩
  · exact (hC.off y hy).1 h
  · exact (hC.off y hy).2 t (hR.low (k := 0) (θ := 0) ht) h

/-- **The chart on the bank** near a point of the side `d`. -/
theorem side_frm (hC : Cut l z γ x τ) (hr : Run z γ c x)
    {t₀ : ℝ} (ht : t₀ ∈ sideInt l d) :
    ∃ (q : ℚ) (_ : Ray.live (around hWin z) γ q) (a b : ℝ), t₀ ∈ Ioo a b ∧ Ioo a b ⊆ sideInt l d ∧
      ∀ e : PlaneRay, Fine e → Reads hWin z γ e q → ∃ gL ζ Z, Frm (localCoord l.f) z e q a b gL ζ Z ∧
        ∀ t ∈ Ioo a b, Z t ∈ Bk d e q := by
  have h1 := hC.seed_pos
  have h2 := hC.seed_lt
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v, u ∈ Ioo 0 l.seed ∧ v ∈ Ioo l.seed l.other ∧ t₀ ∈ Ioo u v := by
    cases d
    · have ht' : t₀ ∈ Ioo l.seed l.other := ht
      obtain ⟨v, hv⟩ := exists_between ht'.2
      exact ⟨l.seed / 2, v, ⟨by linarith, by linarith⟩, ⟨ht'.1.trans hv.1, hv.2⟩, by linarith [ht'.1], hv.1⟩
    · have ht' : t₀ ∈ Ioo 0 l.seed := ht
      obtain ⟨u, hu⟩ := exists_between ht'.1
      obtain ⟨v, hv⟩ := exists_between h2
      exact ⟨u, v, ⟨hu.1, hu.2.trans ht'.2⟩, hv, hu.2, ht'.2.trans hv.1⟩
  have mu := hC.time u ⟨hu.1, hu.2.trans h2⟩ hu.2.ne
  have mv := hC.time v ⟨h1.trans hv.1, hv.2⟩ hv.1.ne'
  obtain ⟨q, hq, q1, q2⟩ := exists_rat hr mu.1 mv.1
  have hold : ∀ t ∈ Ioo u v, localCoord l.f t = z ∨ ∃ r < (q : ℝ), localCoord l.f t = N43_1Fin.pos hWin z γ r := fun t ht' => by
    rcases le_total t l.seed with h | h
    · rcases hC.pastR u hu t ⟨ht'.1.le, h⟩ with h3 | ⟨r, hr', h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨r, hr'.trans_lt q1, h3⟩
    · rcases hC.pastL v hv t ⟨h, ht'.2.le⟩ with h3 | ⟨r, hr', h3⟩
      · exact Or.inl h3
      · exact Or.inr ⟨r, hr'.trans_lt q2, h3⟩
  have main : ∀ e : PlaneRay, Fine e → Reads hWin z γ e q → ∃ gL ζ Z, Frm (localCoord l.f) z e q u v gL ζ Z ∧
      (∀ t ∈ Ioo l.seed v, Z t ∈ Lb e q) ∧ ∀ t ∈ Ioo u l.seed, Z t + 2 * π ∈ Rb e q := fun e he hR => by
    refine exists_sides hC.near he (hC.off_trace hr he hR) ⟨hu.2, hv.1⟩ hC.atSeed (fun t ht' h => ?_) fun t ht' => ?_
    · have h3 : N43_1Fin.pos hWin z γ t = N43_1Fin.pos hWin z γ q := by
        rw [pos_plane hr he hR ht'.le, pos_plane hr he hR le_rfl, h]
      exact ht'.ne (hr.injX.1 (hR.low (k := 0) (θ := 0) ht'.le) hq h3)
    · rcases hold t ht' with h3 | ⟨r, hr', h3⟩
      · exact Or.inl (by rw [h3, sub_self])
      · exact Or.inr ⟨r, hr', by rw [h3, pos_plane hr he hR hr'.le]; ring⟩
  cases d
  · refine ⟨q, hq, l.seed, v, ⟨(show t₀ ∈ Ioo l.seed l.other from ht).1, huv.2⟩, fun t ht' => ⟨ht'.1, ht'.2.trans hv.2⟩, fun e he hR => ?_⟩
    obtain ⟨gL, ζ, Z, h3, h4, -⟩ := main e he hR
    exact ⟨gL, ζ, Z, h3.sub fun t ht' => ⟨hu.2.trans ht'.1, ht'.2⟩, h4⟩
  · refine ⟨q, hq, u, l.seed, ⟨huv.1, (show t₀ ∈ Ioo 0 l.seed from ht).2⟩, fun t ht' => ⟨hu.1.trans ht'.1, ht'.2⟩, fun e he hR => ?_⟩
    obtain ⟨gL, ζ, Z, h3, -, h4⟩ := main e he hR
    refine ⟨_, _, _, (h3.shift 1).sub fun t ht' => ⟨ht'.1, ht'.2.trans hv.1⟩, fun t ht' => ?_⟩
    have := h4 t ht'
    show Z t + 2 * π * ((1 : ℤ) : ℝ) ∈ Rb e q
    rwa [Int.cast_one, mul_one]

/-- What is known near a point `t₀` of the side `d`, in terms of the ray. -/
structure SideNear (l : ArmSlit) (z : ℂ) (γ : Ray) (τ : ℝ → ℝ) (Λ : ℂ × ℂ → ℝ) (k θ : ℝ) (d : Side) (t₀ δ : ℝ) (n : ℤ) : Prop where
  pos : 0 < δ
  sub : Ioo (t₀ - δ) (t₀ + δ) ⊆ sideInt l d
  mono : d.select (StrictMonoOn τ (Ioo (t₀ - δ) (t₀ + δ))) (StrictAntiOn τ (Ioo (t₀ - δ) (t₀ + δ)))
  cont : ContinuousOn τ (Ioo (t₀ - δ) (t₀ + δ))
  arg : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ t' ∈ Ioo (t₀ - δ) (t₀ + δ), τ t < τ t' →
    Λ ((t : ℂ), (t' : ℂ)) = (Passage.ray hWin z γ k θ).arg (τ t) (τ t') - d.select 0 π + n * (2 * π)

/-- **The integer near a point of a side.** The frame is kept for the boundary values. -/
theorem side_near (hC : Cut l z γ x τ) (hr : Run z γ c x) (hΛ : SecArg (localCoord l.f) Λ) (k θ : ℝ) {q : ℝ} (he : Fine e)
    (hR : Reads hWin z γ e q) (hf : Frm (localCoord l.f) z e q a b gL ζ Z) (hsub : Ioo a b ⊆ sideInt l d)
    (hb : ∀ t ∈ Ioo a b, Z t ∈ Bk d e q) {t₀ : ℝ} (ht : t₀ ∈ Ioo a b) :
    ∃ r δ n, Near Λ e q a b gL ζ Z t₀ r δ n ∧ SideNear l z γ τ Λ k θ d t₀ δ n := by
  obtain ⟨T, hT1, hT2, hT3⟩ := N27_1Fin.exists_times he q
  have hT : Times e q T := ⟨hT1, hT2, hT3⟩
  obtain ⟨r, hL⟩ := N27_1Fin.exists_loc (d := d) he hT (hb t₀ ht)
  obtain ⟨δ, hD⟩ := exists_disk hf ht hL.rpos
  obtain ⟨n, hN⟩ := local_arg hΛ he hf hL hD
  have hτ : ∀ t ∈ Ioo a b, τ t = T (Z t) := fun t ht' => by
    obtain ⟨m1, m2, m3⟩ := hT1 _ (N27_1Fin.bk_sub (hb t ht'))
    have h1 := hf.value he ht' m1
    rw [m2, he.exp] at h1
    obtain ⟨n1, n2⟩ := hC.time t (hC.side_sub (hsub ht')).1 (hC.side_sub (hsub ht')).2
    refine hr.injX.1 n1 (hR.low (k := 0) (θ := 0) m3) ?_
    rw [← n2, pos_plane hr he hR m3, ← h1]; ring
  have hin : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), t ∈ Ioo a b := fun t ht' => (hD.sub t ht').1
  refine ⟨r, δ, n, hN, hD.pos, fun t ht' => hsub (hin t ht'), ?_, ?_, ?_⟩
  · cases d
    · intro s hs t ht' hst
      rw [hτ s (hin s hs), hτ t (hin t ht')]
      exact hT.mono (hb s (hin s hs)) (hb t (hin t ht')) (hf.edge.mono (hin s hs) (hin t ht') hst)
    · intro s hs t ht' hst
      rw [hτ s (hin s hs), hτ t (hin t ht')]
      exact hT.anti (hb s (hin s hs)) (hb t (hin t ht')) (hf.edge.mono (hin s hs) (hin t ht') hst)
  · have h1 : ContinuousOn (fun t => T (Z t₀ + (Z t - Z t₀))) (Ioo (t₀ - δ) (t₀ + δ)) :=
      (hL.t_cont he).comp (f := fun t => Z t - Z t₀) ((hf.edge.cont.mono fun t ht' => hin t ht').sub continuousOn_const)
        fun t ht' => (hD.sub t ht').2
    refine h1.congr fun t ht' => ?_
    simp only [add_sub_cancel]
    exact hτ t (hin t ht')
  · intro t ht' t' ht'' hlt
    have m1 := (hD.sub t ht').2
    have m2 := (hD.sub t' ht'').2
    have hne : t ≠ t' := fun h => hlt.ne (by rw [h])
    rw [hN.pair t ht' t' ht'' hne]
    have e1 : ∀ s, Z t₀ + (Z s - Z t₀) = Z s := fun s => by ring
    have h2 := hL.arc he m1 m2 (by rw [e1, e1, ← hτ t (hin t ht'), ← hτ t' (hin t' ht'')]; exact hlt)
    rw [e1, e1, ← hτ t (hin t ht'), ← hτ t' (hin t' ht'')] at h2
    have hle : τ t' ≤ q := by
      rw [hτ t' (hin t' ht'')]; exact (hT1 _ (N27_1Fin.bk_sub (hb t' (hin t' ht'')))).2.2
    rw [IGBlueprint.Lib.N31_5Fin.Com.arg_reads (k := k) (θ := θ) hR he hlt hle, h2]
    have h3 : ((Z t' - Z t₀ - (Z t - Z t₀) : ℝ) : ℂ).arg = d.select 0 π := by
      rw [hτ t (hin t ht'), hτ t' (hin t' ht'')] at hlt
      cases d
      · have h4 : Z t < Z t' := (hT.mono.lt_iff_lt (hb t (hin t ht')) (hb t' (hin t' ht''))).1 hlt
        exact Complex.arg_ofReal_of_nonneg (by linarith)
      · have h4 : Z t' < Z t := (hT.anti.lt_iff_gt (hb t (hin t ht')) (hb t' (hin t' ht''))).1 hlt
        exact Complex.arg_ofReal_of_neg (by linarith)
    rw [h3]; ring

end IGBlueprint.Lib.N43_3Fin.Rst
