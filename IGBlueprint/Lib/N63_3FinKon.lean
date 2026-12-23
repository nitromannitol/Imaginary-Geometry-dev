import IGBlueprint.Lib.N63_3FinHos

/-!
# Node 63.3: the contacts of a copy with a wall

`thr_fin`: a copy goes on along one plane ray at a contact with a wall, when the word is above `-2` there. `gen_nwl`, `bnk_nwl`: the walls at a genuine point
and at a point of a bank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos nearEnd nearEnd_mem)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_1Fin (Cvd Pw Pw_facts Ji)
open IGBlueprint.Lib.N28_4Fin (Nice crv)

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} {j : ℕ}

/-- Where the word is large the copy does not meet the line. -/
theorem str_miss {k : ℝ} {w : Word} {g : HField} {c : Curve} {X : Stage} (H : Str k S w g c X) (q : Side) {x W r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : c.run r = realPt x) (hW : ∀ᶠ y in 𝓝 x, 0 < q.sign*y ∧ w.cum q |y| = W) : W < avoid k := by
  by_contra hn
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 hW
  rw [Real.ball_eq_Ioo] at h1
  refine H.good.misses q (Ioo (x - ε) (x + ε)) W ⟨isOpen_Ioo, isConnected_Ioo (by linarith), fun y hy => (h1 y hy).1, fun y hy => (h1 y hy).2⟩ (not_lt.1 hn) r hr ?_
  rw [H.path, hx]; exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩

/-- At the time `r`, at the point `x` of the line, the curve goes on along one ray of the list, and the chart is injective near `x`. -/
def Onr (d : Host) (s : Side) (A : Curve) (F : SphereMap) (r x : ℝ) : Prop :=
  (∃ i, A.throughVisit r F (d.b.arm i s)) ∧ F (realPt x) ≠ pole ∧ ∃ N ∈ 𝓝 (realPt x), InjOn F (N ∩ closure half)

namespace Hos

variable (h : Hos S d u s)
include h

theorem slit : Slit (arr d u s).stem (arr d u s).z (arr d u s).x (arr d u s).port (arr d u s).seam := h.lan.facts.slit

theorem flow : flowing (dual d.K) := N56_9Fin.flowing_dual h.ctx.hK.1

/-- The field of a copy, read from the plane field of the host. -/
theorem rdg (j : ℕ) : Rdg (chi (dual d.K)) s.opp.θ (localCoord (d.outC ∘ nmap (arr d u s) j)) (nlyr (arr d u s) j) d.b.h :=
  host_rdg h.flow.1 h.ctx.hc (lyr_rdg (K := d.K) (u := u) (s := s) (g := d.g) j h.slit) fun _ hz => nmap_pt h.slit j hz

theorem cont (j : ℕ) : ContinuousOn (d.outC ∘ nmap (arr d u s) j) (closure half) :=
  (N63_1Fin.outC_cont h.ctx.X).comp (nmap_cont h.slit j) (nmap_maps h.slit j)

theorem half_maps (j : ℕ) : MapsTo (nmap (arr d u s) j) half half := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨e1, e2⟩ := nmap_pt h.slit j hz
  rw [e1]; exact ⟨_, e2, rfl⟩

theorem fin (j : ℕ) : MapsTo (d.outC ∘ nmap (arr d u s) j) half (onSphere ⊤) := fun q hq => by
  obtain ⟨z, -, e⟩ := N63_1Fin.outC_mem h.ctx.X (h.half_maps j hq)
  exact ⟨z, mem_univ _, e⟩

theorem inj (j : ℕ) : InjOn (d.outC ∘ nmap (arr d u s) j) half := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
  exact congrArg pt ((h.rdg j).inj hz hw (congrArg value e))

/-- **A copy goes on along one ray at a contact with a wall.** -/
theorem thr_fin {X : Stage} (H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X) (hj : j ≤ (arr d u s).turns)
    {q s' : Side} {l : ℕ} {ρ : ℝ → ℝ} {δ x W r : ℝ} (hN : Nwl (d.outC ∘ nmap (arr d u s) j) x q (Pw d l s') ρ δ)
    (hW : ∀ᶠ y in 𝓝 x, 0 < q.sign*y ∧ (nwrd (arr d u s) j).cum q |y| = W) (hW2 : -2 < W) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : (nrun (arr d u s) j).run r = realPt x) : Onr d s (nrun (arr d u s) j) (d.outC ∘ nmap (arr d u s) j) r x := by
  obtain ⟨E, hE, hCR⟩ := h.rys
  obtain ⟨A, hA, hfld⟩ := (h.rdg j).ex
  have hlc : ∀ i, d.b.arm i s = crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
    obtain ⟨nE, n, hn⟩ := hE i s
    show planeBranch _ (d.b.ray i s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  have hC := h.cop j hj
  rw [show (fun i => d.b.arm i s) = fun i => crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) from funext hlc, ← H.path] at hC
  obtain ⟨nE, n, hn⟩ := hE l s'
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hn
  obtain ⟨i, hi⟩ := kap_thr h.flow h.rig h.rea H.good (h := d.b.h) (θ := s.opp.θ) (b := fun i => Pw d i s) (a := Pw d l s')
    (fun i => by obtain ⟨nE, n, hn⟩ := hE i s; exact Pw_facts nE hn) (fun i => h.pair l i s' s) (fun i => (hE i s).1.ridge _)
    (fun i i' a b hab => hCR i i' s a b hab) (h.cont j) (h.inj j) (h.fin j) p2 (fun t => by rw [p1]; exact (nE.ridge _).arc t) hN hA hfld hW2
    (U := {y | 0 < q.sign*y ∧ (nwrd (arr d u s) j).cum q |y| = W}) hW (fun y hy => hy.1) (fun y hy => hy.2) hC hr (by rw [H.path]; exact hx)
  refine ⟨⟨i, by rw [hlc i, ← H.path]; exact hi⟩, ?_, ?_⟩
  · rw [hN.wall x ⟨by linarith [hN.pos], by linarith [hN.pos]⟩]; exact OnePoint.coe_ne_infty _
  obtain ⟨r₀, hr₀, HR⟩ := kap (h.cont j) (h.inj j) (h.fin j) p2 (fun t => by rw [p1]; exact (nE.ridge _).arc t) hN fun _ => 0
  obtain ⟨-, c2, -, -⟩ := HR r₀ hr₀ le_rfl
  refine ⟨pt '' Metric.ball (x : ℂ) r₀, (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hr₀, rfl⟩, c2.mono ?_⟩
  rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
  exact N62_8Fin.mem_rim hr₀ (N8_4Fin.half_pt.1 hz') (mem_ball_iff_norm.1 hz).le

/-- **The wall at a genuine point.** -/
theorem gen_nwl {x p : ℝ} {t e : Side} (hx : Oki (arr d u s) j x) (ht : t.sign*(arr d u s).port t < t.sign*vv (arr d u s) j x)
    (hp : (arr d u s).stem.hydroChart (realPt (vv (arr d u s) j x)) = realPt p) (he : 0 < e.sign*p) :
    ∃ ρ δ, Nwl (d.outC ∘ nmap (arr d u s) j) x e.opp (Pw d d.i e) ρ δ := by
  have S0 := h.slit
  obtain ⟨E, hE, -⟩ := h.rys
  obtain ⟨T, h1, h2, h3⟩ := c_wall h.ctx (E := E d.i) (fun s => hE d.i s) e
  obtain ⟨nE, n, hn⟩ := hE d.i e
  obtain ⟨p1, -, -⟩ := Pw_facts nE hn
  set pp : ℝ → ℝ := fun y => (value ((arr d u s).stem.hydroChart (realPt (vv (arr d u s) j y)))).re with hpp
  have hre : ∀ v : ℝ, (value ((arr d u s).stem.hydroChart (realPt v))).re = (hf (arr d u s).stem v).re := fun v => by rw [S0.f_real]; rfl
  have hcv := (N62_7Fin.re_cont S0).continuousAt (x := vv (arr d u s) j x)
  have hcp : ContinuousAt pp x := ContinuousAt.comp (g := fun v : ℝ => (value ((arr d u s).stem.hydroChart (realPt v))).re) hcv (vv_cont hx)
  have hp0 : pp x = p := by simp only [hpp]; rw [hp]; exact Complex.ofReal_re p
  have h4 : ∀ᶠ y in 𝓝 x, 0 < e.sign*pp y := (continuousAt_const.mul hcp).eventually (lt_mem_nhds (by show 0 < e.sign*pp x; rw [hp0]; exact he))
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 ((oki_near hx).and (((vv_cont hx).tendsto.eventually (out_open _ t ht)).and h4))
  rw [Real.ball_eq_Ioo] at hD
  refine ⟨T ∘ pp, δ, nwl_of h.ctx.hc h1 h2 p1 h3 (h.half_maps j) hδ (fun y hy => ?_) (fun y hy y' hy' hyy => ?_) (fun y hy => (hD y hy).2.2) fun y hy => ?_⟩
  · exact (ContinuousAt.comp (g := fun v : ℝ => (value ((arr d u s).stem.hydroChart (realPt v))).re) (N62_7Fin.re_cont S0).continuousAt
      (vv_cont (hD y hy).1.1)).continuousWithinAt
  · show (value _).re < (value _).re
    rw [hre, hre]
    exact hf_lt S0 t (hD y hy).2.1 (hD y' hy').2.1 (vv_mono S0 (hD y hy).1.1 (hD y' hy').1.1 ((hD y' hy').1.2.trans (hD y hy).1.2.symm) hyy)
  · rw [nmap_vv (hD y hy).1.1, S0.f_real, (S0.out_real (out_not t (hD y hy).2.1)).2]
    show _ = realPt (value _).re
    rw [hre]; rfl

/-- **The wall at a point of a bank.** -/
theorem bnk_nwl {x : ℝ} {t : Side} (hx : Oki (arr d u s) j x) (ht : vv (arr d u s) j x ∈ uIoo (arr d u s).seam ((arr d u s).port t)) :
    ∃ l ρ δ, Nwl (d.outC ∘ nmap (arr d u s) j) x t (Pw d l s) ρ δ := by
  have S0 := h.slit
  obtain ⟨E, hE, -⟩ := h.rys
  obtain ⟨T, hT⟩ := h.logl
  have hlc : ∀ i, d.b.arm i s = crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
    obtain ⟨nE, n, hn⟩ := hE i s
    show planeBranch _ (d.b.ray i s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  have hC := h.stem
  rw [show (fun i => d.b.arm i s) = fun i => crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) from funext hlc] at hC
  obtain ⟨l, δ, hδ, ρ, r1, r2, r3⟩ := stm_wal S0 hT t ht (N63_1Fin.outC_cont h.ctx.X) (outC_inj h.ctx.hc)
    (fun q hq => by obtain ⟨z, -, e⟩ := N63_1Fin.outC_mem h.ctx.X hq; exact ⟨z, mem_univ _, e⟩) (fun i => (hE i s).1.ridge _) hC
  obtain ⟨nE, n, hn⟩ := hE l s
  obtain ⟨p1, -, -⟩ := Pw_facts nE hn
  obtain ⟨δ', hδ', hD⟩ := Metric.eventually_nhds_iff_ball.1 ((oki_near hx).and ((vv_cont hx).tendsto.eventually
    (Ioo_mem_nhds (show vv (arr d u s) j x - δ < vv (arr d u s) j x by linarith) (show vv (arr d u s) j x < vv (arr d u s) j x + δ by linarith))))
  rw [Real.ball_eq_Ioo] at hD
  refine ⟨l, ρ ∘ vv (arr d u s) j, δ', hδ', ?_, ?_, ?_, ?_⟩
  · exact r1.comp (fun y hy => (vv_cont (hD y hy).1.1).continuousWithinAt) fun y hy => (hD y hy).2
  · exact fun y hy y' hy' hyy => r2 (hD y hy).2 (hD y' hy').2
      (vv_mono S0 (hD y hy).1.1 (hD y' hy').1.1 ((hD y' hy').1.2.trans (hD y hy).1.2.symm) hyy)
  · intro y hy
    show d.outC (nmap (arr d u s) j (realPt y)) = _
    rw [nmap_vv (hD y hy).1.1, r3 _ (hD y hy).2, p1]; rfl
  · rintro _ ⟨z, hz, rfl⟩ y hy e
    have h1 : pt z ∈ half := ⟨z, hz, rfl⟩
    have h2 := outC_inj h.ctx.hc (subset_closure (h.half_maps j h1)) (nmap_maps S0 j (N7_3Fin.realPt_mem _)) e
    obtain ⟨v, hv, e1⟩ := (nin_turn S0 j).maps h1
    rw [nmap_vv (hD y hy).1.1, S0.f_real] at h2
    have h3 : nmap (arr d u s) j (pt z) = pt (hf (arr d u s).stem v) := by
      show (arr d u s).stem.hydroChart (nin (arr d u s) j (pt z)) = _
      rw [← e1]; exact S0.f_pt (le_of_lt hv)
    rw [h3] at h2
    exact S0.real_notMem _ (OnePoint.coe_injective h2 ▸ S0.bij.mapsTo hv)

end Hos

end IGBlueprint.Lib.N63_3Fin
