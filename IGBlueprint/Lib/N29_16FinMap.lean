import IGBlueprint.Lib.N29_16FinRel
import IGBlueprint.Lib.N29_12FinShift

/-!
# Node 29.16: one Borel map for all heights

The continuation of height `v` for `h` is the continuation of height zero for `h + v`
(`cont_shift`), and it has the period of the ordinary seed (`cont_period`). A continuation may run
with any clock (`cont_change`). `exists_map`: one Borel map of the field gives the continuation of
height zero at every field which is good on all discs, with no exceptional set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-! ### Heights and constants -/

theorem collar_le {d : TravelDisk} (hd : d.allowed U) : d.collar ≤ U := fun x hx => by
  refine (hd.2.2.2 (subset_closure ?_)).1
  have h4 : x ∈ points (ballWin d.z (2 * d.r)) := hx
  show x ∈ points (ballWin d.z (3 * d.r))
  rw [points_ball] at h4 ⊢
  exact Metric.ball_subset_ball (by linarith [hd.1]) h4

theorem move_const {W V : Window} {z : ℂ} (hW : ∀ y ∈ points W, y + z ∈ points V) (c d : ℝ)
    (f : Fld V) : moveField W z c (shift f d) = moveField W z (c + d) f := by
  refine N25_2.fld_ext fun ψ => ?_
  rw [moveField_apply hW, moveField_apply hW, N25_2Pin.shift_apply, mass_bk]
  ring

theorem read_shift {d : TravelDisk} (hd : d.allowed U) (z : ℂ) (l : Sheet) (c v : ℝ) (h : Fld U) :
    d.read p z c l (shift h v) = d.read p z (c + v) l h := by
  unfold TravelDisk.read
  rw [field_shift (collar_le hd), move_const around_maps]

theorem read_period (d : TravelDisk) (z : ℂ) (l : Sheet) (v : ℝ) (n : ℤ) (h : Fld U) :
    d.read p z (v + n * (sd p.q).r) l h = d.read p z v l h := by
  unfold TravelDisk.read
  rw [← move_const around_maps, move_shift around_maps]
  dsimp only
  rw [reduce_shift_int]

/-- A continuation depends only on the readings. -/
theorem cont_congr {h' : Fld U} {v' : ℝ} (H : ∀ d : TravelDisk, d.allowed U → ∀ z l,
    d.read p z v' l h' = d.read p z v l h) {a : OffRay} (ha : a.continuation p u₀ v h) :
    a.continuation p u₀ v' h' := by
  refine ⟨ha.1, fun d hd hw l hl0 hl hlog => ?_, fun t ht => ?_⟩
  · rw [H d hd]; exact ha.2.1 d hd hw l hl0 hl hlog
  · obtain ⟨d, l, z, hd, h1, h2, h3, h4, s, r, i, j, h5⟩ := ha.2.2 t ht
    refine ⟨d, l, z, hd, h1, h2, h3, h4, s, r, i, j, ?_⟩
    rw [H d hd]; exact h5

theorem cont_shift {a : OffRay} :
    a.continuation p u₀ 0 (shift h v) ↔ a.continuation p u₀ v h := by
  have H : ∀ d : TravelDisk, d.allowed U → ∀ z l,
      d.read p z 0 l (shift h v) = d.read p z v l h := fun d hd z l => by
    rw [read_shift hd, zero_add]
  exact ⟨cont_congr fun d hd z l => (H d hd z l).symm, cont_congr H⟩

theorem cont_period (n : ℤ) {a : OffRay} :
    a.continuation p u₀ (v + n * (sd p.q).r) h ↔ a.continuation p u₀ v h :=
  ⟨cont_congr fun d _ z l => (read_period d z l v n h).symm,
    cont_congr fun d _ z l => read_period d z l v n h⟩

/-! ### Change of clock -/

theorem arc_comp {α : ℝ → ℂ} (hα : Continuous α) (τ : ℝ ≃o ℝ) {s r : ℝ} (hsr : s < r) :
    arc (α ∘ τ) s r = arc α (τ s) (τ r) :=
  arc_of_fol hsr (hα.comp τ.continuous).continuousOn hα.continuousOn
    ⟨τ.continuous.continuousOn, τ.strictMono.strictMonoOn _, fun _ _ => rfl⟩

theorem cont_change {a : OffRay} (ha : a.continuation p u₀ v h) {τ : ℝ ≃o ℝ}
    (hτ : ∀ t ≤ 0, τ t = t) : (⟨a.u ∘ τ⟩ : OffRay).continuation p u₀ v h := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := ha
  have h0 : τ 0 = 0 := hτ 0 le_rfl
  have hs0 : τ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, h0]
  have hpos : Continuous a.pos := Complex.continuous_exp.comp h1
  have hp : (⟨a.u ∘ τ⟩ : OffRay).pos = a.pos ∘ τ := rfl
  have hgt : ∀ {s}, 0 < s → 0 < τ s := fun hs => by rw [← h0]; exact τ.strictMono hs
  have hgt' : ∀ {s}, 0 < s → 0 < τ.symm s := fun hs => by rw [← hs0]; exact τ.symm.strictMono hs
  refine ⟨⟨h1.comp τ.continuous, fun t ht => ?_, ?_, offRay_localArc (h1.comp τ.continuous)
    fun s hs => ?_, fun z hz hT => h5 z hz ?_⟩, fun d hd hw l hl0 hl hlog => ?_, fun t ht => ?_⟩
  · show a.u (τ t) = u₀
    rw [hτ t ht]; exact h2 t ht
  · rw [hp]; exact (range_comp_subset_range _ _).trans h3
  · rw [hp]; exact locArc_change (locArc_of (h4 _ (hgt hs)))
  · rw [hp] at hT
    have := hT.comp τ.symm.tendsto_atTop
    refine this.congr fun r => ?_
    simp
  · obtain ⟨t, ht, he⟩ := h6 d hd hw l hl0 hl hlog
    refine ⟨τ.symm t, hgt' ht, Eq.trans ?_ he⟩
    show arc (a.pos ∘ τ) 0 _ = arc a.pos 0 t
    rw [arc_comp hpos τ (hgt' ht), h0, OrderIso.apply_symm_apply]
  · obtain ⟨d, l, z, hd, e1, e2, e3, e4, s, r, i, j, f1, f2, f3, f4, f5, f6, f7, f8⟩ := h7 _ (hgt ht)
    refine ⟨d, l, z, hd, e1, e2, e3, e4, τ.symm s, τ.symm r, i, j, hgt' f1, ?_, ?_, fun m hm => ?_,
      f5, f6, f7, Eq.trans ?_ f8⟩
    · rw [OrderIso.symm_apply_lt]; exact f2
    · rw [OrderIso.lt_symm_apply]; exact f3
    · exact f4 (τ m) ⟨τ.symm_apply_le.1 hm.1, τ.le_symm_apply.1 hm.2⟩
    · show arc (a.pos ∘ τ) _ _ = arc a.pos s r
      rw [arc_comp hpos τ (τ.symm.strictMono (f2.trans f3)), OrderIso.apply_symm_apply,
        OrderIso.apply_symm_apply]

/-! ### The relation and the continuation -/

theorem cont_of_rc {y : Pt}
    (H : Rc U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y)
    (hw : Complex.exp u₀ = w) : (⟨y⟩ : OffRay).continuation p u₀ v h := by
  subst hw
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5, h6⟩ := H
  refine ⟨⟨y.continuous, h1, ?_, offRay_localArc y.continuous h3, fun z hz hT => h4 ⟨z, hz, hT⟩⟩,
    ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact ⟨h2 t, Complex.exp_ne_zero _⟩
  · intro d hd hin l hl0 hl hlog
    obtain ⟨x, N, rfl, hN, hov⟩ := sheet_label hd hl0 hl
    have hc := inside_sub_collar _ hd.1 (subset_closure hin)
    obtain ⟨t, ht, h7⟩ := h5 ⟨(x, N), hd, hin, hov, (hN hc).symm.trans hlog⟩
    exact ⟨t, ht, h7.trans (read_congr hN _ _).symm⟩
  · intro t ht
    obtain ⟨s, r, hs, hr, a, h7, h8, i, j, h9, h10, h11, h12⟩ := h6 t ht
    exact ⟨td a.1.1.1, discSheet 0 (ratC a.1.1.1.1) a.1.1.2, rs a.1.2, a.2.1,
      ratPoint_iff.2 ⟨_, rfl⟩, a.2.2.1, rfl, a.2.2.2, s, r, i, j, h7, hs, hr, h8, h9, h10, h11, h12⟩

theorem rc_of_cont {a : OffRay} (hc : a.continuation p u₀ v h) (hcan : Can a.pos)
    (hw : Complex.exp u₀ = w) :
    Rc U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset a.u := by
  subst hw
  refine ⟨⟨hc.1.2.1, fun t => (hc.1.2.2.1 ⟨t, rfl⟩).1, fun s hs => locArc_of (hc.1.2.2.2.1 s hs),
    fun ⟨z, hz, hT⟩ => hc.1.2.2.2.2 z hz hT, fun q hq => hcan q hq⟩, fun i => ?_, fun t ht => ?_⟩
  · exact hc.2.1 _ i.2.1 i.2.2.1 _ rfl i.2.2.2.1 i.2.2.2.2
  · obtain ⟨d, l, z, hd, hzr, hz, hl0, hl, s, r, i, j, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hc.2.2 t ht
    obtain ⟨x, N, rfl, hN, hov⟩ := sheet_label hd hl0 hl
    obtain ⟨q, rfl⟩ := ratPoint_iff.1 hzr
    obtain ⟨n, hn⟩ := rs_range q
    rw [← hn] at hz h8
    have hsub := inside_sub_collar _ hd.1
    refine ⟨s, r, h2, h3, ⟨((x, N), n), hd, hz, hov⟩, h1, fun m hm => ⟨(h4 m hm).1, ?_⟩,
      i, j, h5, h6, h7, h8.trans (congrArg (fun c : Curve => c.part i j) (read_congr hN _ _))⟩
    exact (hN (hsub (subset_closure (h4 m hm).1))).symm.trans (h4 m hm).2

theorem rc_unique (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hU : w ∈ points U)
    (hw : Complex.exp u₀ = w) {y y' : Pt}
    (H : Rc U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y)
    (H' : Rc U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y') :
    y = y' := by
  have h1 := same_of_cont hv hh (hw ▸ hU) (cont_of_rc H hw) (cont_of_rc H' hw)
  have c : ∀ y : Pt, Continuous fun r => Complex.exp (y r) := fun y =>
    Complex.continuous_exp.comp y.continuous
  have h2 := canon_unique (c y) H.1.arcs (c y') H'.1.arcs (can_of_rat (c y) H.1.arcs H.1.clock)
    (can_of_rat (c y') H'.1.arcs H'.1.clock) h1
  have h0 : y 0 = y' 0 := (H.1.start 0 le_rfl).trans (H'.1.start 0 le_rfl).symm
  have h3 : EqOn y y' (Ici 0) := log_eqOn isPreconnected_Ici y.continuous.continuousOn
    y'.continuous.continuousOn (fun r hr => h2 r hr) self_mem_Ici h0
  refine ContinuousMap.ext fun t => ?_
  rcases le_total 0 t with ht | ht
  · exact h3 ht
  · exact (H.1.start t ht).trans (H'.1.start t ht).symm

theorem exists_rc (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hU : w ∈ points U)
    (hw : Complex.exp u₀ = w) : ∃ y : Pt,
      Rc U u₀ (fun i : Fst U w u₀ => fstRead p v i h) (fun a => innRead p v a h) lset y := by
  obtain ⟨y, hy, hb, -⟩ := exists_reg (hk := hk) (hG := hG) hv hh hU hw
  have hc := cont_of_reg hv hh hw hy hb
  obtain ⟨τ, h1, h2⟩ := exists_canon (Complex.continuous_exp.comp hy.cont) fun s hs =>
    (hy.fl s hs).locArc
  have h3 := cont_change hc h1
  exact ⟨⟨y ∘ τ, hy.cont.comp τ.continuous⟩, rc_of_cont h3 h2 hw⟩

/-! ### The map -/

/-- The field carries on every disc a plane field of the class `B`. -/
def Carries (p : Seed) (B : Set PlaneField) (h : Fld U) : Prop :=
  ∀ L : Lab, L.ok U → ∃ g, g ∈ B ∧ Fits p.q p h L g

theorem measurableSet_fits {L : Lab} (hL : L.ok U) {B : Set PlaneField} (hB : MeasurableSet B) :
    MeasurableSet {x : Fld U × PlaneField | x.2 ∈ B ∧ Fits p.q p x.1 L x.2} := by
  have : StandardBorelSpace (Fld L.win) := LQGMetric.standardBorelSpace_distOn L.win
  have h1 : {x : Fld U × PlaneField | x.2 ∈ B ∧ Fits p.q p x.1 L x.2} = Prod.snd ⁻¹' B ∩
      ⋃ j : ℤ, {x | restrictField L.win x.2 =
        shift (L.sh.field L.win p x.1) (j * (sd p.q).r)} := by
    ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iUnion]; rfl
  rw [h1]
  refine (measurable_snd hB).inter (MeasurableSet.iUnion fun j => measurableSet_eq_fun ?_ ?_)
  · exact (N25_2.measurable_restrictField le_top).comp measurable_snd
  · exact N25_2.measurable_shiftMap.comp (((N25_2.measurable_add_fld _).comp
      ((N25_2.measurable_restrictField hL.le).comp measurable_fst)).prodMk measurable_const)

/-- **One Borel map of the field.** -/
theorem exists_map (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (U : Window)
    (hU : Complex.exp u₀ ∈ points U) {B : Set PlaneField} (hB : MeasurableSet B)
    (hBg : ∀ g ∈ B, Gd hk hG F 0 (Complex.exp u₀) g ∧ Gr F 0 (Complex.exp u₀) g) :
    ∃ G : Fld U → Pt, Measurable G ∧ ∀ h, Carries p B h →
      (⟨G h⟩ : OffRay).continuation p u₀ 0 h := by
  have hs1 : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  have hs2 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨τ, hτ, hP⟩ := hs1.polish
  obtain ⟨τ', hτ', hP'⟩ := hs2.polish
  have hgh : ∀ h : Fld U, Carries p B h → Gh hk hG F 0 (Complex.exp u₀) h := fun h hh L hL => by
    obtain ⟨g, hg, hf⟩ := hh L hL; exact ⟨g, hBg g hg, hf⟩
  have : Nonempty Lab := ⟨⟨0, 0, 0⟩⟩
  obtain ⟨G, hGm, hGe⟩ := @exists_sel_all (Fld U) τ hP _ hτ PlaneField τ' hP' _ hτ'
    (Fst U (Complex.exp u₀) u₀) (Inn U) Lab _ _ _ _ U u₀ (fun i => fstRead p 0 i)
    (fun i => measurable_read hk hG i.2.1 i.2.2.1 _) (fun a => innRead p 0 a)
    (fun a => measurable_read hk hG a.2.1 a.2.2.1 _) lset isOpen_lset (fun L => L.ok U)
    (fun L => {x | x.2 ∈ B ∧ Fits p.q p x.1 L x.2}) (fun L hL => measurableSet_fits hL hB)
    (fun h hh => exists_rc (zero_mul _) (hgh h hh) hU rfl)
    (fun h hh y y' => rc_unique (zero_mul _) (hgh h hh) hU rfl)
  exact ⟨G, hGm, fun h hh => cont_of_rc (hGe h hh) rfl⟩

end IGBlueprint.Lib.N29_16Fin
