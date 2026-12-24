import IGBlueprint.Lib.N78_MzqSen
import IGBlueprint.Lib.N78_MzqPre
import IGBlueprint.Lib.N78_MzaArr

/-!
# Node 78.1, `SeenStep`: the boundary line on the clock of the moving path

`lens_clock`: the traversal `X` of the lens, seen by `look`, is the path on the clock `γ`. `stop_time`: the time of a stop. `own_rest`: the rest of the line up to the edge gives
the rest of the crossing. `stub_join`: a stub which ends in the lens is the path before the lens and the line up to the stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mzq
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Muf IGBlueprint.Lib.N78_Mxt
open IGBlueprint.Lib.N78_Mxy (look edgeOf TipFits)
open IGBlueprint.Lib.N78_Mxf (Stop)
open IGBlueprint.Lib.N78_Mwc (Role plc)
open IGBlueprint.Lib.N77_5Second (Span)
open IGBlueprint.Lib.N77_5FinFst.Len (Clk ex)
open IGBlueprint.Lib.N78_Mxh (Sees)
open IGBlueprint.Lib.N78_CcdFin (Pth)

attribute [-instance] IGBlueprint.curveTopology

/-- The line `X` is the path `M` from `ρ` to `τ`, on the clock `γ`. -/
structure Gam (l : Lens) (X M : Curve) (ρ τ : ℝ) (γ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn γ (Icc 0 1)
  cont : ContinuousOn γ (Icc 0 1)
  maps : MapsTo γ (Icc 0 1) (Icc ρ τ)
  zero : γ 0 = ρ
  one : γ 1 = τ
  onto : ∀ v ∈ Icc ρ τ, ∃ u ∈ Icc (0:ℝ) 1, γ u = v
  run : ∀ u ∈ Icc (0:ℝ) 1, look l (X.run u) = M.run (γ u)

theorem sees_inj {X : Curve} (h : Sees X) : InjOn X.run (Ico 0 1) := fun _ ha _ hb e => h.1 ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ e

/-- **The line on the clock of the path.** -/
theorem lens_clock {F M X : Curve} (ho : Ov F M) (hM : M ∈ properCurves) {i : lensIdx F} {s t : ℝ} (S : Span (Lf F i) (lf F M) s t) {φ ψ : ℝ → ℝ}
    (hc : Clk M (lf F M) φ ψ) (hX : lensPart F (Lf F i) M = X) (hs : Sees X) : ∃ γ, Gam (Lf F i) X M (φ s) (φ t) γ := by
  have hXs := hs.2.2.1
  have h1 := N77_5FinPrd.Flw.piece_map (trip ho).hb (Lf_inc i).1.1 (crs ho i) S
  have h2 := N78_SlnFin.mid_eq (F := N77_5FinFst.Len.ex (lf F M)) (G := M.run) hc.mono hc.cφ (N17_2Window.continuous_run M).continuousOn
    hc.mφ (fun x hx => (hc.run x hx).symm) S.s0 S.t1 S.lt.le
  have h3 : X.map (look (Lf F i)) = M.part (φ s) (φ t) := by
    rw [N60_4Fin.map_congr (f := look (Lf F i)) (g := N77_5FinPrd.lensMap (Lf F i)) fun x hx => N78_Mza.look_lens (hXs hx), ← hX]
    exact h1.trans h2
  have hlt := hc.mono S.s0 S.t1 S.lt
  obtain ⟨γ, g1, g2, g3, g4⟩ := N78_Mza.exists_time (M := M) (by rw [hM.1, hM.2.1]; exact OnePoint.coe_ne_infty _)
    ((N78_Myw.look_cont' ho (i := i)).mono hXs) (hc.mφ S.s0).1 hlt (hc.mφ S.t1).2 h3
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hst : StrictMonoOn γ (Icc 0 1) := strict_of g1 (sees_inj hs) hs.2.2.2 (N78_Myw.look_inj ho) g4
  refine ⟨γ, hst, N78_Mzl.mono_cont hst g2 g3, g2, ?_, ?_, g3, g4⟩
  · obtain ⟨u, hu, e⟩ := g3 _ ⟨le_rfl, hlt.le⟩
    exact le_antisymm (e ▸ g1 m0 hu hu.1) (g2 m0).1
  · obtain ⟨u, hu, e⟩ := g3 _ ⟨hlt.le, le_rfl⟩
    exact le_antisymm (g2 m1).2 (e ▸ g1 hu m1 hu.2)

/-- **The time of a stop.** -/
theorem stop_time {S : Stop} (hS : S.good) {E : Set Sph} {X : Curve} (hX : X.run 0 = pt 0) (ha : S.alive E X) :
    ∃ a ∈ Icc (0:ℝ) 1, S.rest X = X.part a 1 ∧ Disjoint (X.part 0 a).trace E ∧ (S = none → a = 0) ∧ (S ≠ none → S.head X = X.part 0 a) := by
  cases S with
  | none =>
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, (N60_4Fin.part_all X).symm, ?_, fun _ => rfl, fun h => absurd rfl h⟩
    rw [N15_1.trace_part X le_rfl le_rfl zero_le_one, Icc_self, image_singleton, disjoint_singleton_left, hX]
    exact ha
  | some S =>
    obtain ⟨t, ht, e⟩ := (hS.1.2.2 X ha.1.1).1
    obtain ⟨s, hs, e1, e2⟩ : ∃ s ∈ unitInterval, X.part 0 s = S.cut X ∧ X.part s 1 = S.tail X :=
      Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, X.part 0 t = S.cut X ∧ X.part t 1 = c) ⟨_, t, ht, e, rfl⟩
    refine ⟨s, hs, e2.symm, by rw [e1]; exact ha.2.1, fun h => (by cases h), fun _ => ?_⟩
    rw [e1]; exact ite_eq_left ha.1.1

/-- **The rest of the line gives the rest of the crossing.** -/
theorem own_rest {I : AnnularCut} {s : Bool} {M B X : Curve} {β : ℝ → ℂ} {θ : ℝ → ℝ} {t₁ t₂ ρ τ : ℝ} (hmk : I.marked) (hsm : I.stubMark)
    (R : Role I s M B β θ t₁ t₂) {l : Lens} {γ : ℝ → ℝ} (G : Gam l X M ρ τ γ) (hρ : 0 ≤ ρ) (hτ : τ ≤ 1) (hs : Sees X) (hXf : X.finish = pole)
    (hlk : ContinuousOn (look l) (closure half)) {j : Bool} (L : N78_Mza.Lands I.outer j M t₂) (ht : t₂ ∈ Icc ρ τ) {S : Stop} {a u₀ : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hr : S.rest X = X.part a 1) (hd : Disjoint (X.part 0 a).trace (edgeOf l I.outer)) (h0 : 0 ≤ u₀) (h1 : u₀ < 1)
    (hu : γ a = plc t₁ t₂ u₀) {g : Sph → Sph} (hg : EqOn g (look l) (closure half)) :
    Rest g (((I, pt (β u₀)), (S.rest X).through (edgeOf l I.outer)), Curve.ofFun fun u => pt (β (u₀ + (1 - u₀) * u))) := by
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hXp : ∀ u ∈ Ico (0:ℝ) 1, X.run u ≠ pole := fun u hu e =>
    hu.2.ne (hs.1 ⟨hu.1, hu.2.le⟩ m1 (e.trans hXf.symm))
  obtain ⟨hit, gT, hlt⟩ := N78_Mza.edge_time L hlk hs.2.2.1 hXp hρ hτ G.mono.monotoneOn G.maps G.onto G.run ht
  set T := X.firstTime (edgeOf l I.outer) with hTd
  have hTm : T ∈ Icc (0:ℝ) 1 := N4_1.firstTime_mem _ _
  have haT : a < T := lt_of_not_ge fun h => disjoint_left.1 hd (by rw [N15_1.trace_part X le_rfl ha.1 ha.2]; exact ⟨_, ⟨hTm.1, h⟩, rfl⟩) hit
  have gT' : γ T = t₂ := by
    obtain ⟨u, hu, e⟩ := G.onto t₂ ht
    have : T ≤ u := not_lt.1 fun h => absurd (hlt u hu h) (by rw [e]; exact lt_irrefl _)
    exact le_antisymm (e ▸ G.mono.monotoneOn hTm hu this) gT
  rw [hr, ← through_tail X _ (N78_Mza.edge_closed hlk) a ha.1 haT.le, ← hTd]
  obtain ⟨κ, k1, k2, k3, k4, k5, k6⟩ := part_clock (sees_inj hs) ha.1 haT hTm.2
  have hin : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * κ v ∈ Icc a T := fun v hv => aff_mem haT.le (k3 hv)
  have hin' : ∀ v ∈ Icc (0:ℝ) 1, a + (T - a) * κ v ∈ Icc (0:ℝ) 1 := fun v hv => ⟨ha.1.trans (hin v hv).1, (hin v hv).2.trans hTm.2⟩
  set P := plc t₁ t₂ u₀ with hP
  have p1 : plc t₁ t₂ 1 = t₂ := by unfold plc; ring
  have hPt : 0 < t₂ - P := by rw [← p1]; exact sub_pos.2 (N78_Mwc.plc_mono R.lt h1)
  have hTa : 0 < T - a := sub_pos.2 haT
  have hu1 : 0 < 1 - u₀ := sub_pos.2 h1
  have hon : ∀ w ∈ Icc (0:ℝ) 1, u₀ + (1 - u₀) * w ∈ Icc (0:ℝ) 1 := fun w hw => ⟨h0.trans (aff_mem h1.le hw).1, (aff_mem h1.le hw).2⟩
  have hψ : ∀ v ∈ Icc (0:ℝ) 1, (γ (a + (T - a) * κ v) - P) / (t₂ - P) ∈ Icc (0:ℝ) 1 := fun v hv => by
    have b1 := G.mono.monotoneOn ha (hin' v hv) (hin v hv).1
    have b2 := G.mono.monotoneOn (hin' v hv) hTm (hin v hv).2
    rw [hu] at b1; rw [gT'] at b2
    exact ⟨div_nonneg (by linarith) hPt.le, (div_le_one hPt).2 (by linarith)⟩
  have key := rest_of (I := I) hmk (g := g) (Y := X.part a T) (ζ := fun w => β (u₀ + (1 - u₀) * w)) (ψ := fun v => (γ (a + (T - a) * κ v) - P) / (t₂ - P))
    (R.lift.cont.comp (by fun_prop) hon)
    (fun x hx y hy hxy => div_lt_div_of_pos_right (sub_lt_sub_right (G.mono (hin' x hx) (hin' y hy) (by
      have := mul_lt_mul_of_pos_left (k1 hx hy hxy) hTa; linarith)) _) hPt)
    (((G.cont.comp (continuousOn_const.add (continuousOn_const.mul k2)) hin').sub continuousOn_const).div_const _)
    hψ
    (by show (γ (a + (T - a) * κ 0) - P) / (t₂ - P) = 0; rw [k4, mul_zero, add_zero, hu, sub_self, zero_div])
    (by show (γ (a + (T - a) * κ 1) - P) / (t₂ - P) = 1; rw [k5, mul_one, add_sub_cancel, gT', div_self hPt.ne'])
    (fun v hv => by
      show I.logPoint (β (u₀ + (1 - u₀) * ((γ (a + (T - a) * κ v) - P) / (t₂ - P)))) = _
      rw [k6 v hv, hg (hs.2.2.1 ⟨_, hin' v hv, rfl⟩), G.run _ (hin' v hv), R.lift.reads _ (hon _ (hψ v hv))]
      congr 1
      have := plc_aff (t₁ := t₁) (t₂ := t₂) u₀ 1 ((γ (a + (T - a) * κ v) - P) / (t₂ - P))
      rw [p1, ← hP, mul_div_cancel₀ _ hPt.ne', add_sub_cancel] at this
      exact this)
    (fun w hw => R.lift.closed _ (hon w hw))
    (fun c d hc hcd hd => by
      obtain ⟨u, hu, h⟩ := role_dense hsm R (a := u₀ + (1 - u₀) * c) (b := u₀ + (1 - u₀) * d) (by nlinarith) (by nlinarith) (by nlinarith)
      refine ⟨(u - u₀) / (1 - u₀), ⟨(lt_div_iff₀ hu1).2 (by linarith [hu.1]), (div_lt_iff₀ hu1).2 (by linarith [hu.2])⟩, ?_⟩
      show (β (u₀ + (1 - u₀) * ((u - u₀) / (1 - u₀)))).re ∈ _
      rw [mul_div_cancel₀ _ hu1.ne', add_sub_cancel]; exact h)
  have e0 : u₀ + (1 - u₀) * 0 = u₀ := by ring
  rw [e0] at key
  exact key

/-- The line up to a time, seen by `look`. -/
theorem head_map {M X : Curve} {l : Lens} {ρ τ : ℝ} {γ : ℝ → ℝ} (G : Gam l X M ρ τ γ) (hs : Sees X) {a t₁ : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hat : γ a = t₁)
    {g : Sph → Sph} (hg : EqOn g (look l) (closure half)) : (X.part 0 a).map g = M.part ρ t₁ := by
  have h3 := N47_2Fin.part_of (d := M) (G := fun u => look l (X.run u)) (σ := γ) ha.1 (G.cont.mono (Icc_subset_Icc_right ha.2))
    (G.mono.monotoneOn.mono (Icc_subset_Icc_right ha.2)) fun t ht => (G.run t ⟨ht.1, ht.2.trans ha.2⟩).symm
  rw [G.zero, hat] at h3
  rw [h3]
  refine N1_2.ofFun_congr fun u hu => ?_
  show g ((X.part 0 a).run u) = _
  have hau : a * u ∈ Icc (0:ℝ) 1 := unitInterval.mul_mem ha hu
  rw [N1_1.part_run X ha hu, hg (hs.2.2.1 ⟨_, hau, rfl⟩), sub_zero, zero_add]

/-- **A stub which ends in the lens.** -/
theorem stub_join {M X : Curve} {l : Lens} {ρ τ : ℝ} {γ : ℝ → ℝ} (G : Gam l X M ρ τ γ) (hρ : 0 < ρ) (hM : 0 < N1_1.Lc M) (hs : Sees X) {a t₁ : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hat : γ a = t₁) (h1 : t₁ ≤ 1) (hlt : ρ < t₁) (hne : M.run ρ ≠ M.run t₁) {g : Sph → Sph} (hg : EqOn g (look l) (closure half)) :
    M.part 0 t₁ = (M.part 0 ρ).join ((X.part 0 a).map g) := by
  have h0 : 0 < t₁ := hρ.trans hlt
  have ht : t₁ ∈ unitInterval := ⟨h0.le, h1⟩
  have m1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hq : ρ / t₁ ∈ Ioo (0:ℝ) 1 := ⟨div_pos hρ h0, (div_lt_one h0).2 hlt⟩
  have e1 : t₁ * (ρ / t₁) = ρ := mul_div_cancel₀ _ h0.ne'
  have a1 : (M.part 0 t₁).part 0 (ρ / t₁) = M.part 0 ρ := by rw [N1_1.part_part M ht (Ioo_subset_Icc_self hq), e1]
  have a2 : (M.part 0 t₁).part (ρ / t₁) 1 = M.part ρ t₁ := by
    refine N1_2.ofFun_congr fun u hu => ?_
    have h2 := aff_mem hq.2.le hu
    rw [N1_1.part_run M ht ⟨hq.1.le.trans h2.1, h2.2⟩]
    congr 1
    calc t₁ * (ρ / t₁ + (1 - ρ / t₁) * u) = t₁ * (ρ / t₁) + (t₁ - t₁ * (ρ / t₁)) * u := by ring
      _ = _ := by rw [e1]
  have a3 := head_map G hs ha hat hg
  have := N1_1J.join_part (M.part 0 t₁) hq (by rw [N1_1.Lc_part M ht]; exact mul_pos h0 hM) (by
    rw [N1_1.part_run M ht (Ioo_subset_Icc_self hq), N1_1.part_run M ht m1, e1, mul_one]; exact hne)
  rw [a1, a2] at this
  rw [a3, this]

end IGBlueprint.Lib.N78_Mzq
