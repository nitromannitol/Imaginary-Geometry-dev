import IGBlueprint.Lib.N63_3FinJWrd
import IGBlueprint.Lib.N63_3FinKps

/-!
# Node 63.3: a boundary line at a contact with the walls of a clean host

`hos_car`: the facts on one clean host and on its boundary lines, for one carrier. `fol_out`: a passage which arrives with a curve goes on with it, when the
curve is a piece of one ray of the list near the time. **`lin_out`**: this holds for a boundary line at a point of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N63_1Fin (Pw Pw_facts Rys fol_mat)
open IGBlueprint.Lib.N28_4Fin (Nice Ridge CR crv pos)
open IGBlueprint.Lib.N28_2Fin (Fol)

/-- **One clean host, one arrival and the boundary lines.** -/
theorem hos_car (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) {u : ℂ} (hu : u ∈ H) :
    ∃ S : ℝ → Set Sample, Every fun d => (∀ s, Hos (S d.K) d u s) ∧ Lns (S d.K) d := by
  obtain ⟨S, hS⟩ := exists_car
  refine ⟨S, ?_⟩
  have h1 := every_and (ctx_host I) (every_and (lan_host R25 I hu (fun K hK => (hS K hK).1)) (skp_host I hu))
  have h2 := every_and (stem_host R25 I hu) (cop_host R25 I hu)
  have h3 := every_and N63_1Fin.rys_host (N63_1Fin.pair_host (S := S) (fun K hK => (hS K hK).1))
  refine every_mono (every_and (every_and h1 (every_and h2 h3)) (lin_host I fun K hK => (hS K hK).1)) fun d hK H => ⟨fun s => ?_, H.2⟩
  obtain ⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩ := H.1
  exact ⟨a1, a2 s, (a3 s (a2 s).hit).1, (a3 s (a2 s).hit).2, a4 s, a5 s, a6, a7, (hS _ hK).2.1, (hS _ hK).2.2⟩

/-- **A passage which arrives with a curve goes on with it**, when the curve is a piece of a ray of the family near the time. -/
theorem fol_out {ι : Type} {Y : ι → ℝ → ℂ} {z : ι → ℂ} (hR : ∀ i, Ridge (Y i) (z i)) (hCR : ∀ i i' a b, Y i a = Y i' b → CR (Y i) (Y i') a b)
    {f : ℝ → Sph} {g : ℝ → ℂ} {a b r v : ℝ} {i l : ι} {τ : ℝ → ℝ} (ha : a < r) (hb : r < b) (hg : ∀ t ∈ Icc a b, f t = pt (g t)) (hτ : Fol g (Y i) a b τ)
    (hI : Inc f (fun t => pt (Y l t)) r v) : Out f (fun t => pt (Y l t)) r v := by
  obtain ⟨T₀, hT₀, t₀, φ, A⟩ := hI
  set c := max a T₀ with hc
  have c1 : c < r := max_lt ha hT₀
  have hm : ∀ q ∈ Icc c r, q ∈ Icc T₀ r := fun q hq => ⟨(le_max_right _ _).trans hq.1, hq.2⟩
  have hσ : Fol g (Y l) c r φ := by
    refine ⟨A.cont.mono hm, A.mono.mono hm, fun q hq => ?_⟩
    have e1 := A.eq _ (hm q hq)
    rw [hg q ⟨(le_max_left _ _).trans hq.1, hq.2.trans hb.le⟩] at e1
    exact (OnePoint.coe_injective e1).symm
  obtain ⟨ρ, h1, h2⟩ := fol_mat (hR l) (hR i) (fun x y hxy => hCR l i x y hxy) hσ hτ c1 ha hb
  have h3 := N28_4Fin.Fol.eqOn (hR l).arc (h2.mono' le_rfl hb.le) hσ h1 c1.le ⟨c1.le, le_rfl⟩
  have hm' : ∀ q ∈ Icc r b, q ∈ Icc c b := fun q hq => ⟨c1.le.trans hq.1, hq.2⟩
  refine ⟨b, hb, _, ρ, h2.cont.mono hm', h2.mono.mono hm', h3.trans A.hi, rfl, fun q hq => ?_⟩
  rw [hg q ⟨ha.le.trans hq.1, hq.2⟩, h2.pos _ (hm' q hq)]

theorem trn_half (y : ℝ) : MapsTo (translate (y : ℂ)) half half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, trn_H y hz, rfl⟩

theorem trn_inj (y : ℝ) : InjOn (translate (y : ℂ)) half := by
  rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ e
  exact congrArg pt (add_right_cancel (OnePoint.coe_injective e : z + (y : ℂ) = w + (y : ℂ)))

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side}

/-- **At a point of the wall a passage which arrives with a boundary line goes on with it.** -/
theorem lin_out (h : Hos S d u s) (L : Lns S d) {e : Side} {x : ℝ} (hx : 0 < e.sign * x) (y : ℚ) (hy : 0 < e.opp.sign * (x - y)) (n : ℤ)
    (h1 : -lam (dual d.K) < e.opp.sign * lhv d.K s e n) (h2 : e.opp.sign * lhv d.K s e n < lam (dual d.K)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hrx : (lnc d.K y (s.θ + n * (2 * π)) d.g).run r = realPt (x - y)) {l : ℕ} {v : ℝ}
    (hI : Inc (fun t => d.outC (translate ((y : ℝ) : ℂ) ((lnc d.K y (s.θ + n * (2 * π)) d.g).run t))) (Ps (ray d l s)) r v) :
    Out (fun t => d.outC (translate ((y : ℝ) : ℂ) ((lnc d.K y (s.θ + n * (2 * π)) d.g).run t))) (Ps (ray d l s)) r v := by
  have hK := h.ctx.hK
  have hc := h.ctx.hc
  have hlm := lam_pos hK
  have hos : e.opp.sign = -e.sign := N63_1Fin.sign_opp e
  have hy' : 0 < e.sign * (y : ℝ) := by rw [hos] at hy; nlinarith
  have hl := lnw_legal hK s e n hy' h1 h2
  obtain ⟨X, H⟩ := L.str s y n hl
  have hC := L.cov s y n hl
  obtain ⟨E, hE, hCR⟩ := h.rys
  set c := lnc d.K y (s.θ + n * (2 * π)) d.g with hcd
  set F : SphereMap := d.outC ∘ translate ((y : ℝ) : ℂ) with hFd
  have hlc : ∀ i, d.b.arm i s = crv (pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
    obtain ⟨nE, n, hn⟩ := hE i s
    show planeBranch _ (d.b.ray i s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  -- the chart
  have hF : ContinuousOn F (closure half) := (N63_1Fin.outC_cont h.ctx.X).comp (N5_2.continuous_translate _).continuousOn (N43_3Fin.maps_translate y)
  have hR := host_rdg h.flow.1 hc (lnm_rdg d.K y s n d.g) fun z hz => ⟨trn_loc y z, trn_H y hz⟩
  obtain ⟨A, hA, hfld⟩ := hR.ex
  have hi : InjOn F half := fun p hp q hq e => trn_inj y hp hq (outC_inj hc (subset_closure (trn_half y hp)) (subset_closure (trn_half y hq)) e)
  have hfin : MapsTo F half (onSphere ⊤) := fun q hq => by
    obtain ⟨z, -, e⟩ := N63_1Fin.outC_mem h.ctx.X (trn_half y hq)
    exact ⟨z, mem_univ _, e⟩
  -- the wall
  obtain ⟨T, w1, w2, w3⟩ := c_wall h.ctx (E := E d.i) (fun s => hE d.i s) e
  obtain ⟨nE, m, hm⟩ := hE d.i e
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hm
  have hδ : ∀ᶠ t in 𝓝 (x - y), 0 < e.sign * (t + y) :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ => e.sign * (t + y))).mem_nhds (by show 0 < e.sign * (x - y + y); rwa [sub_add_cancel])
  obtain ⟨δ, hδ0, hD⟩ := Metric.eventually_nhds_iff_ball.1 hδ
  rw [Real.ball_eq_Ioo] at hD
  have hN : Nwl F (x - y) e.opp (Pw d d.i e) (T ∘ fun t => t + y) δ := nwl_of hc w1 w2 p1 w3 (trn_half y) hδ0 (by fun_prop)
    (fun a _ b _ hab => by show a + (y : ℝ) < b + y; linarith) (fun t ht => hD t ht) fun t _ => by
      show pt (((t : ℝ) : ℂ) + ((y : ℝ) : ℂ)) = pt ((t + (y : ℝ) : ℝ) : ℂ)
      push_cast; rfl
  -- the line goes on along one ray
  have hW := lnw_cum hK s e e.opp n hx hy
  have hC' : N63_1Fin.Cvd X.path F fun i => crv (pos (E i s) (d.b.label i)) (d.b.label i) := by
    rw [H.path]
    have := hC
    rwa [show (fun i => d.b.arm i s) = fun i => crv (pos (E i s) (d.b.label i)) (d.b.label i) from funext hlc] at this
  have hla : ∀ t, N28_2Fin.LocArc (Pw d d.i e).pos t := fun t => by rw [p1]; exact (nE.ridge _).arc t
  have hW2 : -2 < e.opp.sign * lhv d.K s e n / lam (dual d.K) - 1 := by
    have : -1 < e.opp.sign * lhv d.K s e n / lam (dual d.K) := (lt_div_iff₀ hlm).2 (by linarith)
    linarith
  obtain ⟨i, hi'⟩ := kap_thr h.flow h.rig h.rea H.good (h := d.b.h) (θ := s.opp.θ) (b := fun i => Pw d i s) (a := Pw d d.i e)
    (fun i => by obtain ⟨nE, n, hn⟩ := hE i s; exact Pw_facts nE hn) (fun i => h.pair d.i i e s) (fun i => (hE i s).1.ridge _)
    (fun i i' a b hab => hCR i i' s a b hab) hF hi hfin p2 hla hN hA hfld hW2 hW (fun t ht => ht.1) (fun t ht => ht.2) hC' hr (by rw [H.path]; exact hrx)
  rw [H.path] at hi'
  -- near the time
  have hin : InjOn c.run (Ico 0 1) := by rw [← H.path]; exact H.good.inj
  have hAc : c.trace ⊆ closure half := by rw [← H.path]; exact H.good.upper
  have hf : F (c.run r) ≠ pole := by
    rw [hrx, hN.wall (x - y) ⟨by linarith, by linarith⟩]; exact OnePoint.coe_ne_infty _
  have hNi : ∃ N ∈ 𝓝 (c.run r), InjOn F (N ∩ closure half) := by
    obtain ⟨r₀, hr₀, HR⟩ := kap hF hi hfin p2 hla hN fun _ => 0
    obtain ⟨-, c2, -, -⟩ := HR r₀ hr₀ le_rfl
    rw [hrx]
    refine ⟨pt '' Metric.ball ((x - y : ℝ) : ℂ) r₀, (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hr₀, rfl⟩, c2.mono ?_⟩
    rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    exact N62_8Fin.mem_rim hr₀ (N8_4Fin.half_pt.1 hz') (mem_ball_iff_norm.1 hz).le
  obtain ⟨ε, hε, HW⟩ := win_ev hr hin (fun t ht => hAc ⟨t, ht, rfl⟩) hF hf hNi
  obtain ⟨a, b, a1, b1, a2, b2, τ, hτ⟩ := thr_fol ((hE i s).1.ridge _) hF hAc hε HW hi'
  obtain ⟨-, g1, -, -⟩ := HW a b a2 b2
  have hY : Ps (ray d l s) = fun t => pt (pos (E l s) (d.b.label l) t) := funext fun t => by
    obtain ⟨nE, n, hn⟩ := hE l s
    show pt ((Pw d l s).pos t) = _
    rw [(Pw_facts nE hn).1]
  rw [hY] at hI ⊢
  exact fol_out (Y := fun i => pos (E i s) (d.b.label i)) (z := d.b.label) (fun i => (hE i s).1.ridge _) (fun i i' a b hab => hCR i i' s a b hab) a1 b1 g1 hτ hI

end IGBlueprint.Lib.N63_3Fin
