import IGBlueprint.Lib.N53_4FinLim

/-!
# Node 53.4: the record of the chain is read from the record of the visit

`Sur.read_U`: the regions. `Sur.read_record`: the record of the chain in the sense of 34.2: the filling is the path in the record, its clock and the
two marks are limits of their values at the earlier visits.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_4Fin

open scoped IGBlueprint.Lib.N46_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (rec_ac rec_map rec_congr meas_none meas_opt)
open IGBlueprint.Lib.N34_5Fin.Rea (rec_comp)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N46_3Fin (cod meas_cod cod_eq std_wp)

variable {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {i j l : ℕ}

theorem Fil.w_cont {h : WPField p.r} (H : Fil K G p z h) : Continuous (drv (strp K p h)) := H.geo.marks.1.2.1
theorem Fil.v_cont {h : WPField p.r} (H : Fil K G p z h) : Continuous (sep (strp K p h)) := continuousOn_univ.1 H.geo.marks.2.1.2.1

theorem lmt_meas {X Y : Type} [MeasurableSpace X] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Inhabited Y]
    {f : X → ℕ → Option (ℝ × Y)} {g : X → ℝ} (hf : Measurable f) (hg : Measurable g) : Measurable fun x => lmt (f x) (g x) := by
  have h1 := meas_lmt (Y := Y)
  generalize (lmt : (ℕ → Option (ℝ × Y)) → ℝ → Y) = m at h1 ⊢
  exact h1.comp (hf.prodMk hg)

/-- The clocks of the earlier visits. -/
def ls1 (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) (j : ℕ) : Option (ℝ × ℝ) :=
  if h ∈ Er K G p z i j then some (tm K G p z j h, clk K G p z h (tm K G p z j h)) else none

/-- The marks in the section of the visit to `i`. -/
def mks (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) (s : ℝ) : ℝ × ℝ :=
  (drv (strp K p h) s + (lowVisits K G p z).pin h i * fullTurn, sep (strp K p h) s + (lowVisits K G p z).pin h i * fullTurn)

/-- The marks at the earlier visits. -/
def ls2 (K : ℝ) (G : HGraph) (p : Seed) (z : SeedList) (i : ℕ) (h : WPField p.r) (j : ℕ) : Option (ℝ × ℝ × ℝ) :=
  if h ∈ Er K G p z i j then some (clk K G p z h (tm K G p z j h), mks K G p z i h (clk K G p z h (tm K G p z j h))) else none

theorem At.lim1 {h : WPField p.r} (A : At K G p z i h) {x : ℝ} (hx : x ≤ tm K G p z i h) : lmt (ls1 K G p z i h) x = clk K G p z h x := by
  refine lmt_eq (fun k y e => ?_) ((A.fil.clk_cont).continuousAt (isOpen_Iio.mem_nhds (hx.trans_lt (A.fil.tm_lt A.act)))) fun ε hε => ?_
  · unfold ls1 at e
    by_cases h1 : h ∈ Er K G p z i k
    · rw [ite_eq_left h1] at e; rw [← Option.some_injective _ e]
    · rw [ite_eq_right h1] at e; exact absurd e.symm (Option.some_ne_none _)
  · obtain ⟨j, h1, h2⟩ := A.near hx hε
    exact ⟨j, _, ite_eq_left h1, h2⟩

theorem At.lim2 {h : WPField p.r} (A : At K G p z i h) {x : ℝ} (hx : x ≤ clk K G p z h (tm K G p z i h)) :
    lmt (ls2 K G p z i h) x = mks K G p z i h x := by
  have hc : Continuous (mks K G p z i h) := (A.fil.w_cont.add continuous_const).prodMk (A.fil.v_cont.add continuous_const)
  refine lmt_eq (fun k y e => ?_) hc.continuousAt fun ε hε => ?_
  · unfold ls2 at e
    by_cases h1 : h ∈ Er K G p z i k
    · rw [ite_eq_left h1] at e; rw [← Option.some_injective _ e]
    · rw [ite_eq_right h1] at e; exact absurd e.symm (Option.some_ne_none _)
  · obtain ⟨j, h1, h2⟩ := A.near_clk hx hε
    exact ⟨j, _, ite_eq_left h1, h2⟩

/-- The data for the record. -/
abbrev Dat := ℝ × Rec × (ℕ → Option (ℝ × ℝ)) × (ℕ → Option (ℝ × ℝ × ℝ)) × (ℝ → Window) × ℝ × ℝ × ℝ

/-- The record of the chain from the data. -/
def mkr (y : Dat) :
    (ℝ → ℂ) × (ℝ → ℝ) × (ℝ → Window) × (ℝ → ℝ) × (ℝ → ℝ) :=
  let a := y.2.2.2.2.2.2.1 - fracTurn y.2.2.2.2.2.2.1
  (fun x => value (N46_2Fin.evl y.2.1.2.1 (Real.exp (min y.1 x) * 1)), fun x => lmt y.2.2.1 (min y.1 x), y.2.2.2.2.1,
    fun r => (lmt y.2.2.2.1 (min y.2.2.2.2.2.1 r)).1 - a, fun r => (lmt y.2.2.2.1 (min y.2.2.2.2.2.1 r)).2 - a)

section Mk
attribute [local irreducible] lmt

theorem m1 : Measurable fun y : Dat => y.1 := measurable_fst
theorem m2 : Measurable fun y : Dat => y.2.1.2.1 := measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
theorem m3 : Measurable fun y : Dat => y.2.2.1 := measurable_fst.comp (measurable_snd.comp measurable_snd)
theorem t3 : Measurable fun y : Dat => y.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
theorem m4 : Measurable fun y : Dat => y.2.2.2.1 := measurable_fst.comp t3
theorem m5 : Measurable fun y : Dat => y.2.2.2.2.1 := measurable_fst.comp (measurable_snd.comp t3)
theorem t5 : Measurable fun y : Dat => y.2.2.2.2.2 := measurable_snd.comp (measurable_snd.comp t3)
theorem m6 : Measurable fun y : Dat => y.2.2.2.2.2.1 := measurable_fst.comp t5
theorem m7 : Measurable fun y : Dat => y.2.2.2.2.2.2.1 := measurable_fst.comp (measurable_snd.comp t5)
theorem ma : Measurable fun y : Dat => y.2.2.2.2.2.2.1 - fracTurn y.2.2.2.2.2.2.1 := m7.sub (N22_1Fin.measurable_fracTurn.comp m7)
theorem l2 (r : ℝ) : Measurable fun y : Dat => lmt y.2.2.2.1 (min y.2.2.2.2.2.1 r) :=
  lmt_meas m4 (m6.min measurable_const)
theorem c1 : Measurable fun (y : Dat) (x : ℝ) => value (N46_2Fin.evl y.2.1.2.1 (Real.exp (min y.1 x) * 1)) := measurable_pi_iff.2 fun _ =>
    N1_1.measurable_value.comp ((N46_2Fin.meas_evl 1).comp ((Real.measurable_exp.comp (m1.min measurable_const)).prodMk m2))
theorem c2 : Measurable fun (y : Dat) (x : ℝ) => lmt y.2.2.1 (min y.1 x) := measurable_pi_iff.2 fun _ =>
    lmt_meas m3 (m1.min measurable_const)
theorem c4 : Measurable fun (y : Dat) (r : ℝ) => (lmt y.2.2.2.1 (min y.2.2.2.2.2.1 r)).1 - (y.2.2.2.2.2.2.1 - fracTurn y.2.2.2.2.2.2.1) :=
    measurable_pi_iff.2 fun r => (measurable_fst.comp (l2 r)).sub ma
theorem c5 : Measurable fun (y : Dat) (r : ℝ) => (lmt y.2.2.2.1 (min y.2.2.2.2.2.1 r)).2 - (y.2.2.2.2.2.2.1 - fracTurn y.2.2.2.2.2.2.1) :=
    measurable_pi_iff.2 fun r => (measurable_snd.comp (l2 r)).sub ma
end Mk

theorem meas_mkr : Measurable mkr := c1.prodMk (c2.prodMk (m5.prodMk (c4.prodMk c5)))

namespace Sur
variable (S : Sur K G p z)
include S

theorem clk_aem (V : ViewStep) (i : ℕ) : AEMeasurable (fun h => clk K G p z h (tm K G p z i h)) (Qi K G p z i) :=
  measurable_fst.comp_aemeasurable (N34_5Fin.Recovers.meas (S.read_self V i))

/-- **The regions up to the visit.** -/
theorem read_U (V : ViewStep) (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i)
    fun h r => (chn K G p z h).U (min (clk K G p z h (tm K G p z i h)) r) := by
  obtain ⟨F, m, h1⟩ := N46_3Fin.joint_win S.mbl.U (S.geo.mono fun h H => N46_3Fin.region_right H.valid H.marks.1.1)
  have ht := S.clk_aem V i
  have hf : IsFiniteMeasure (Qi K G p z i) := nu_self (K := K) (G := G) (p := p) (z := z) i ▸ S.fin i i
  have h2 : ∀ᵐ h ∂Qi K G p z i, ∀ t, win ((strp K p h).regionAt t) = F (h, t) := ae_restrict_of_ae h1
  refine Recovers.trans (rec_map (S.rec_aem i) meas_cod) (N34_5Fin.Rea.recovers_fun N2_3.measurable_wcode N2_3.measurable_wdec N2_3.wdec_wcode (std_wp S.hr _)
    (meas_cod.comp_aemeasurable (S.rec_aem i)) (G' := fun q => F (q.1, min (ht.mk _ q.1) q.2))
    (m.comp (measurable_fst.prodMk ((ht.measurable_mk.comp measurable_fst).min measurable_snd))) ?_ (S.at_ae i) ?_)
  · filter_upwards [h2, ht.ae_eq_mk] with h a b t
    show win _ = _
    rw [a, ← b]
  · intro h A h' B e t
    obtain ⟨e1, e2, -⟩ := cod_eq e
    have T := tw_of A B e1 e2
    rw [T.time, T.clk le_rfl]
    exact (T.reg A B (min_le_left _ _)).symm

theorem read_ls1 (V : ViewStep) (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i) (ls1 K G p z i) :=
  S.listed fun j => Recovers.pair (S.read_tm i j) (rec_comp (G := two K G p z j) (f := fun q : ℝ × ℝ × ℝ => q.1) (S.read_two V i j) measurable_fst)

theorem read_ls2 (V : ViewStep) (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i) (ls2 K G p z i) := by
  have m : Measurable fun y : (ℝ × ℝ × ℝ) × ℤ => (y.1.1, y.1.2.1 - y.2 * fullTurn, y.1.2.2 - y.2 * fullTurn) := by
    have h1 : Measurable fun y : (ℝ × ℝ × ℝ) × ℤ => (y.2 : ℝ) * fullTurn :=
      ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp measurable_snd).mul_const _
    exact (by fun_prop : Measurable fun y : (ℝ × ℝ × ℝ) × ℤ => y.1.1).prodMk
      (((by fun_prop : Measurable fun y : (ℝ × ℝ × ℝ) × ℤ => y.1.2.1).sub h1).prodMk ((by fun_prop : Measurable fun y : (ℝ × ℝ × ℝ) × ℤ => y.1.2.2).sub h1))
  refine S.listed fun j => rec_congr (rec_comp (Recovers.pair (S.read_two V i j) (S.read_diff i j)) m) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun h => ?_)
  unfold two mks
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show _ + _ - _ = _ + _; push_cast; ring
  · show _ + _ - _ = _ + _; push_cast; ring

/-- **The record of the chain at a visit.** -/
theorem read_record (V : ViewStep) (i : ℕ) : Recovers (Qi K G p z i) (rc K G p z i) fun h => (chn K G p z h).record (tm K G p z i h) := by
  have r0 : Recovers (Qi K G p z i) (rc K G p z i) (rc K G p z i) := ⟨S.rec_aem i, id, measurable_id, ae_of_all _ fun _ => rfl⟩
  have r1 : Recovers (Qi K G p z i) (rc K G p z i) (tm K G p z i) := nu_self (K := K) (G := G) (p := p) (z := z) i ▸ S.read_tm i i
  have r := Recovers.pair r1 (Recovers.pair r0 (Recovers.pair (S.read_ls1 V i) (Recovers.pair (S.read_ls2 V i) (Recovers.pair (S.read_U V i) (S.read_self V i)))))
  refine rec_congr (rec_comp r meas_mkr) (ae_of_all _ fun _ => rfl) ((S.at_ae i).mono fun h A => ?_)
  have e0 : fracTurn (two K G p z i h).2.1 = fracTurn (drv (strp K p h) (clk K G p z h (tm K G p z i h))) := N34_5Fin.Rea.frac_turn _ _
  refine Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (Prod.ext rfl (Prod.ext (funext fun r => ?_) (funext fun r => ?_))))
  · show value (N46_2Fin.evl (rc K G p z i h).2.1 (Real.exp (min (tm K G p z i h) x) * 1)) = eta K G p z h (min (tm K G p z i h) x)
    rw [N46_2Fin.evl_eq A.path_cont, mul_one, A.eta_path (min_le_left _ _)]
  · exact A.lim1 (min_le_left _ _)
  · show (lmt (ls2 K G p z i h) (min (clk K G p z h (tm K G p z i h)) r)).1 - ((two K G p z i h).2.1 - fracTurn (two K G p z i h).2.1) =
      drv (strp K p h) (min (clk K G p z h (tm K G p z i h)) r) - (drv (strp K p h) (clk K G p z h (tm K G p z i h)) - fracTurn (drv (strp K p h) (clk K G p z h (tm K G p z i h))))
    rw [e0, A.lim2 (min_le_left _ _)]; unfold two mks; ring
  · show (lmt (ls2 K G p z i h) (min (clk K G p z h (tm K G p z i h)) r)).2 - ((two K G p z i h).2.1 - fracTurn (two K G p z i h).2.1) =
      sep (strp K p h) (min (clk K G p z h (tm K G p z i h)) r) - (drv (strp K p h) (clk K G p z h (tm K G p z i h)) - fracTurn (drv (strp K p h) (clk K G p z h (tm K G p z i h))))
    rw [e0, A.lim2 (min_le_left _ _)]; unfold two mks; ring

end Sur

end IGBlueprint.Lib.N53_4Fin
