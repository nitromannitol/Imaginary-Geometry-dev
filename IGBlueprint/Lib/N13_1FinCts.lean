import IGBlueprint.Lib.N13_1FinLm

/-!
# Node 13.1: the density is continuous

`charts_rel`: the charts of the node are dilations of the charts of any data `Two` with the same region.
`dens_lim`: the density converges along converging channels, end segments and paths.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N13_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_4Fin
open IGBlueprint.Lib.N17_2Chart (mem_half aff aff_pt pole_mem pt_zero_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem aff_half {c : ℝ} (hc : 0 < c) : aff c 0 '' half = half := by
  refine subset_antisymm (image_subset_iff.2 (Emb.aff hc 0).up) fun p hp => ?_
  exact ⟨aff c⁻¹ 0 p, (Emb.aff (inv_pos.2 hc) 0).up hp, congrFun (aff_inv' hc.ne') p⟩

theorem map_aff_map {c : Curve} (hc : c.trace ⊆ closure half) {a : ℝ} (ha : 0 < a) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) : (c.map (aff a 0)).map f = c.map (f ∘ aff a 0) :=
  N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc (Emb.aff ha 0).cont
    (Emb.aff ha 0).maps hf

theorem frame_scaled {G : Channel} (hG : G.good) {c : ℝ} (hc : 0 < c) :
    Emb (fr G ∘ aff c 0) ∧ (fr G ∘ aff c 0) (pt 0) = pt 0 ∧ (fr G ∘ aff c 0) '' half = G.region := by
  have h := fr_spec hG
  exact ⟨h.emb.comp (Emb.aff hc 0), by rw [Function.comp_apply, aff_zero, h.zero],
    by rw [image_comp, aff_half hc, h.img]⟩

/-- **The charts of the node are determined up to dilations.** -/
theorem charts_rel {G : Channel} (hG : G.good) {e : StubPair} {n : ℝ} (he : e.inside G.region n)
    {F A B h₁ h₂ : SphereMap} {a b : Curve} {r₁ r₂ : Side → ℝ → ℝ} (T : Two F e A B a b h₁ h₂ r₁ r₂)
    (hF : F '' half = G.region) :
    (∃ α : ℝ, 0 < α ∧ EqOn (G.chartA e) (A ∘ aff α 0) (closure half)) ∧
      ∃ β : ℝ, 0 < β ∧ EqOn (G.chartB e) (B ∘ aff β 0) (closure half) := by
  obtain ⟨_, _, _, _, _, _, T₀⟩ := exists_two hG he
  have cA := T₀.fA.cht
  have cB := T₀.fB.cht
  rw [T₀.imA, T₀.A0, T₀.A1, (fr_spec hG).img] at cA
  rw [T₀.imB, T₀.B0, T₀.B1, (fr_spec hG).img] at cB
  refine ⟨T.fA.unique ?_, T.fB.unique ?_⟩
  · rw [T.imA, T.A0, T.A1, hF]; exact cA
  · rw [T.imB, T.B0, T.B1, hF]; exact cB

theorem dat_scaled {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {G : Channel} (hG : G.good)
    {c : ℝ} (hc : G = none → c = 1) : Dat (fr G ∘ aff c 0) k (G.data p k) (dS p hp G) (dV p hp k G) := by
  have h := dat hp hw k hG
  refine ⟨h.word, h.ge, fun s j => ?_⟩
  match G, hc with
  | none, hc => rw [hc rfl, aff_one]; rfl
  | some t, _ =>
    have h1 : (dS p hp (some t)).posn s j = 0 := by
      have : j = (0 : Fin (0 + 1)) := Subsingleton.elim (α := Fin 1) _ _
      rw [this]; rfl
    rw [h1]
    show fr (some t) (aff c 0 (pt 0)) = pt 0
    rw [aff_zero]; exact (fr_spec hG).zero

theorem density_tend {p : Profile} (hp : p.valid) (k : ℝ) {c : ℕ → Curve} {c' : Curve}
    (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n)) (hM' : Middle c') :
    Tendsto (fun n => p.density k (c n)) atTop (𝓝 (p.density k c')) := by
  have key : ∀ s, Tendsto (fun n => p.factor k s (c n)) atTop (𝓝 (p.factor k s c')) := fun s => by
    unfold Profile.factor
    by_cases h : p.required s
    · simp only [h, ite_true]
      have hN := nrm_of_middle hM' s
      have hu := hp.1 s
      have hx := N7_2Fin.xW_mem hu s
      have hm := N7_2Fin.xW_mono hu s
      refine (tendsto_finsetProd _ fun i _ => ?_).mul (tendsto_finsetProd _ fun i _ =>
        tendsto_finsetProd _ fun j _ => ?_)
      · exact (sideD_lim hc hM hM' (fun _ => hx i) (hx i) tendsto_const_nhds).rpow_const
          (.inl (hN.sideD_pos (hx i)).ne')
      · split_ifs with hij
        · exact (tendsto_const_nhds.sub (ratio_lim hc hM hM' (fun _ => hx i) (hx i) tendsto_const_nhds
            (fun _ => hx j) (hx j) tendsto_const_nhds)).rpow_const (.inl (hN.ratio (hx i) (hx j) (hm hij)).ne')
        · exact tendsto_const_nhds
    · simp only [h, ite_false]; exact tendsto_const_nhds
  exact (key .left).mul (key .right)

theorem density_pos {p : Profile} (hp : p.valid) (k : ℝ) {c : Curve} (hM : Middle c) : 0 < p.density k c := by
  rw [N7_2Fin.density_eq hp fun s _ => nrm_of_middle hM s]; exact Real.exp_pos _

theorem tilt_pos (G : Channel) {p : Profile} (hp : p.valid) (k : ℝ) {c : Curve} (hM : Middle c) :
    0 < G.tilt p k c := by
  match G with
  | none => exact density_pos hp k hM
  | some _ => exact one_pos

theorem tilt_tend (G : Channel) {p : Profile} (hp : p.valid) (k : ℝ) {c : ℕ → Curve} {c' : Curve}
    (hc : Tendsto c atTop (𝓝 c')) (hM : ∀ n, Middle (c n)) (hM' : Middle c') :
    Tendsto (fun n => G.tilt p k (c n)) atTop (𝓝 (G.tilt p k c')) := by
  match G with
  | none => exact density_tend hp k hc hM hM'
  | some _ => exact tendsto_const_nhds

/-- **The density is positive.** -/
theorem dens_pos {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {G : Channel} {e : StubPair} {n : ℝ}
    {x : Curve} (h : G.admitted e n x) : 0 < G.density p k e x := by
  obtain ⟨τ, σ, hX⟩ := adm h
  obtain ⟨_, _, _, _, _, _, T⟩ := exists_two h.1 h.2.1
  have hD := dat hp hw k h.1
  rw [density_eq', W_eq]
  refine mul_pos (mul_pos (tilt_pos G hp k h.2.2.1) ?_) ?_
  · unfold slF
    rw [T.slit hD _ hX.m₁, T.slit hD _ hX.m₁]
    positivity
  · unfold flF
    rw [T.full hD _ hX.m₂, T.full hD _ hX.m₂]
    positivity

theorem lstA_pole (D : Word) (s : Side) (i : Fin (lstA D s).length) : ((lstA D s).get i).1 ≠ pole := by
  obtain ⟨m, -, h⟩ := List.mem_map.1 (List.get_mem (lstA D s) i)
  rw [← h]; exact OnePoint.coe_ne_infty _

theorem fst_lim {f : ℕ → StubPair} {e : StubPair} (h : Tendsto (fun i => (f i).dist e) atTop (𝓝 0)) :
    Tendsto (fun i => (f i).1) atTop (𝓝 e.1) ∧ Tendsto (fun i => (f i).2) atTop (𝓝 e.2) :=
  ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => le_max_left _ _) h),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => le_max_right _ _) h)⟩

/-- The density converges, when all the channels have the same data. -/
theorem dens_lim₀ {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {G : Channel} {e : StubPair} {n : ℝ}
    {x : Curve} (h : G.admitted e n x) {U : ℕ → Channel} {f : ℕ → StubPair} {y : ℕ → Curve}
    (hy : ∀ i, (U i).admitted (f i) n (y i)) (hA : G.approaches U)
    (hd : ∀ i, (U i).data p k = G.data p k ∧ (U i).tilt p k = G.tilt p k)
    (l1 : Tendsto (fun i => (f i).1) atTop (𝓝 e.1)) (l2 : Tendsto (fun i => (f i).2) atTop (𝓝 e.2))
    (hl : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => (U i).W p k (f i) (y i)) atTop (𝓝 (G.W p k e x)) ∧
      Tendsto (fun i => (U i).density p k (f i) (y i)) atTop (𝓝 (G.density p k e x)) := by
  have hUp : G.region ⊆ half := by rw [← (fr_spec h.1).img]; exact image_subset_iff.2 (fr_spec h.1).emb.up
  obtain ⟨τ, σ, hX⟩ := adm h
  choose τn σn hY using fun i => adm (hy i)
  obtain ⟨c, hc, hc1, hCC⟩ := fr_lim h.1 (fun i => (hy i).1) hA (fun i => (hy i).2.2.1) h.2.2.1
    (fun i => (hy i).2.2.2.1) h.2.2.2.1 hl
  have hFs := fun i => frame_scaled (hy i).1 (hc i)
  obtain ⟨a, b, h₁, h₂, r₁, r₂, T⟩ := exists_two h.1 h.2.1
  obtain ⟨An, Bn, hT, cA, cB⟩ := two_lim T (fun i => (hFs i).1) (fun i => (hFs i).2.1) hCC
    (fun i => ins_of (hFs i).2.2 (hy i).2.1) l1 l2
  choose an bn g₁ g₂ ρ₁ ρ₂ Tn using hT
  choose α hα eA using fun i => (charts_rel (hy i).1 (hy i).2.1 (Tn i) (hFs i).2.2).1
  choose β hβ eB using fun i => (charts_rel (hy i).1 (hy i).2.1 (Tn i) (hFs i).2.2).2
  set y₁ := fun i => ((U i).fromA (f i) (y i)).map (aff (α i) 0) with hy₁
  set y₂ := fun i => ((U i).betweenStubs (f i) (y i)).map (aff (β i) 0) with hy₂
  have M₁ : ∀ i, Middle (y₁ i) := fun i => middle_aff (hα i) (hY i).m₁
  have M₂ : ∀ i, Middle (y₂ i) := fun i => middle_aff (hβ i) (hY i).m₂
  have I1 : ∀ i, (y₁ i).map (An i) = (y i).part (τn i) 1 := fun i => by
    rw [hy₁, map_aff_map (hY i).m₁.1.2.2 (hα i) (Tn i).fA.cont, ← (hY i).p₁]
    exact (N17_2Chart.map_congr (hY i).m₁.1.2.2 (eA i)).symm
  have I2 : ∀ i, (y₂ i).map (Bn i) = (y i).part (σn i) (τn i) := fun i => by
    rw [hy₂, map_aff_map (hY i).m₂.1.2.2 (hβ i) (Tn i).fB.cont, ← (hY i).p₂]
    exact (N17_2Chart.map_congr (hY i).m₂.1.2.2 (eB i)).symm
  have fl := fun {c : ℕ → Curve} {c' : Curve} (h : Tendsto c atTop (𝓝 c')) =>
    (N17_2Ends.continuous_finish.tendsto c').comp h
  have e1 : Tendsto (fun i => (y i).run (τn i)) atTop (𝓝 (x.run τ)) := by
    have := fl l1
    rw [hX.cut.fin1] at this
    exact this.congr fun i => (hY i).cut.fin1
  have e2 : Tendsto (fun i => (y i).run (σn i)) atTop (𝓝 (x.run σ)) := by
    have := fl l2
    rw [hX.cut.fin2] at this
    exact this.congr fun i => (hY i).cut.fin2
  have L1 : Tendsto y₁ atTop (𝓝 (G.fromA e x)) := by
    refine lift_lim cA (fun i => (Tn i).fA.cont) T.fA.cont (fun i => (M₁ i).1.2.2) hX.m₁.1.2.2
      (fun p hp q hq e' => T.fA.sg q hq p (middle_kor hX.m₁ hp) e') ?_
    simp only [I1, hX.p₁]
    exact part_lim hl hX.simple (fun i => (hY i).cut.tI) (fun _ => ⟨zero_le_one, le_rfl⟩) hX.cut.tI
      ⟨zero_le_one, le_rfl⟩ e1 (fl hl)
  have L2 : Tendsto y₂ atTop (𝓝 (G.betweenStubs e x)) := by
    refine lift_lim cB (fun i => (Tn i).fB.cont) T.fB.cont (fun i => (M₂ i).1.2.2) hX.m₂.1.2.2
      (fun p hp q hq e' => T.fB.sg q hq p (middle_kor hX.m₂ hp) e') ?_
    simp only [I2, hX.p₂]
    exact part_lim hl hX.simple (fun i => (hY i).cut.sI) (fun i => (hY i).cut.tI) hX.cut.sI hX.cut.tI e2 e1
  have hD := dat hp hw k h.1
  have hDn := fun i => dat_scaled hp hw k (hy i).1 (hc1 i)
  simp only [(hd _).1] at hDn
  have hi := h.2.1
  have hreg : ∀ {c : Curve}, c.run '' Ioc 0 1 ⊆ G.region → c.finish ∈ half := fun h =>
    hUp (h ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩)
  obtain ⟨key1, key2⟩ := prod_lim (k := k) (D := G.data p k) (fun i s => (Tn i).okA (hDn i) s)
    (fun i s => (Tn i).okB (hDn i) s) (T.okA hD) (T.okB hD) (T.monoB hD) cA cB
    (by rw [T.A0]; exact hreg hi.2.2.2.2.2.2.2.2.2.1) T.A1 (lstA_pole _)
    (by rw [T.B0]; exact hreg hi.2.2.2.2.2.2.2.2.2.2) (by rw [T.B1]; exact hreg hi.2.2.2.2.2.2.2.2.2.1)
    M₁ M₂ hX.m₁ hX.m₂ L1 L2
  have inv : ∀ {c : Curve} {a : ℝ}, 0 < a → Middle c → (c.map (aff a 0)).map (aff a⁻¹ 0) = c := fun ha hc => by
    rw [map_aff_map hc.1.2.2 ha (Emb.aff (inv_pos.2 ha) 0).cont, aff_inv ha.ne']
    exact N1_1.map_id _
  have W1 : Tendsto (fun i => (U i).W p k (f i) (y i)) atTop (𝓝 (G.W p k e x)) := by
    rw [W_eq]
    refine ((tilt_tend G hp k hl (fun i => (hy i).2.2.1) h.2.2.1).mul key1).congr fun i => ?_
    rw [W_eq, (hd i).1, (hd i).2, ← slF_scale ((Tn i).okA (hDn i)) (hα i) (eA i) (M₁ i), hy₁,
      inv (hα i) (hY i).m₁]
  refine ⟨W1, ?_⟩
  rw [density_eq']
  refine (W1.mul key2).congr fun i => ?_
  rw [density_eq', (hd i).1, ← flF_scale ((Tn i).okB (hDn i)) (hβ i) (eB i) (M₂ i), hy₂, inv (hβ i) (hY i).m₂]

/-- **The density is continuous.** -/
theorem dens_lim {p : Profile} (hp : p.valid) (hw : p.one = none) (k : ℝ) {G : Channel} {e : StubPair} {n : ℝ}
    {x : Curve} (h : G.admitted e n x) {U : ℕ → Channel} {f : ℕ → StubPair} {y : ℕ → Curve}
    (hy : ∀ i, (U i).admitted (f i) n (y i)) (hA : G.approaches U)
    (l1 : Tendsto (fun i => (f i).1) atTop (𝓝 e.1)) (l2 : Tendsto (fun i => (f i).2) atTop (𝓝 e.2))
    (hl : Tendsto y atTop (𝓝 x)) :
    Tendsto (fun i => (U i).W p k (f i) (y i)) atTop (𝓝 (G.W p k e x)) ∧
      Tendsto (fun i => (U i).density p k (f i) (y i)) atTop (𝓝 (G.density p k e x)) := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, (U (i + N)).data p k = G.data p k ∧ (U (i + N)).tilt p k = G.tilt p k := by
    match G, hA with
    | none, hA =>
      obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ i in atTop, U i = none from hA)
      exact ⟨N, fun i => by rw [hN _ (Nat.le_add_left _ _)]; exact ⟨rfl, rfl⟩⟩
    | some s, hA =>
      obtain ⟨t, h1, -⟩ := hA
      obtain ⟨N, hN⟩ := eventually_atTop.1 h1
      exact ⟨N, fun i => by rw [hN _ (Nat.le_add_left _ _)]; exact ⟨rfl, rfl⟩⟩
  have hs := tendsto_add_atTop_nat N
  have hA' : G.approaches fun i => U (i + N) := by
    match G, hA with
    | none, hA => exact hs.eventually (show ∀ᶠ i in atTop, U i = none from hA)
    | some s, hA =>
      obtain ⟨t, h1, h2, h3⟩ := hA
      rw [CurveMeas.directedLimit_iff] at h2 h3
      exact ⟨fun i => t (i + N), hs.eventually h1, (CurveMeas.directedLimit_iff _ _).2 (h2.comp hs),
        (CurveMeas.directedLimit_iff _ _).2 (h3.comp hs)⟩
  obtain ⟨h1, h2⟩ := dens_lim₀ hp hw k h (fun i => hy (i + N)) hA' hN (l1.comp hs) (l2.comp hs) (hl.comp hs)
  exact ⟨(tendsto_add_atTop_iff_nat (f := fun i => (U i).W p k (f i) (y i)) N).1 h1,
    (tendsto_add_atTop_iff_nat (f := fun i => (U i).density p k (f i) (y i)) N).1 h2⟩

end IGBlueprint.Lib.N13_1Fin
