import IGBlueprint.Lib.N27_6FinHdk
import IGBlueprint.Lib.N27_6FinWsd
import IGBlueprint.Lib.N29_7FinLim

/-!
# Node 27.6: the exterior mean at one arc of the ray

`BankArc`: a map of a half disc into the logarithmic exterior at time `s` which runs along one arc of the trace, with the index `n` of its
turning. `BankArc.read`: the half disc covers a neighbourhood in the exterior chart, and the exterior mean, read through the map, tends to
the height of the bank, corrected by the index.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N29_7Fin (Psi Vis Lam arc Tp half_of_H half_of_W Lam_spec)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall

structure BankArc (e : PlaneRay) (s ε : ℝ) (F : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (Θ : ℂ → ℝ) (τ : ℝ → ℝ) (n : ℤ) (d : Side) : Prop where
  fine : N29_7Fin.Fine e
  pos : 0 < ε
  diff : DifferentiableOn ℂ F (halfDisk ε)
  cont : ContinuousOn F (hdk ε)
  inj : InjOn F (hdk ε)
  turn : PairLift (hdk ε) F T
  diag : ∀ z ∈ halfDisk ε, Tendsto (T z) (𝓝[≠] z) (𝓝 (Θ z))
  out : ∀ z ∈ halfDisk ε, pt (Complex.exp (F z)) ∈ e.domain s
  tcont : ContinuousOn τ (Ioo (-ε) ε)
  told : ∀ x ∈ Ioo (-ε) ε, τ x < s
  wall : ∀ x ∈ Ioo (-ε) ε, F (x : ℂ) = deck (d.select 0 1) (e.tipLog (τ x))
  mono : d.select (StrictMonoOn τ (Ioo (-ε) ε)) (StrictAntiOn τ (Ioo (-ε) ε))
  index : ∀ u ∈ Ioo (-ε) ε, ∀ v ∈ Ioo (-ε) ε, u < v →
    T u v = d.select (arc e (τ u) (τ v)) (arc e (τ v) (τ u) - π) + n * fullTurn

theorem mem_hdk {ε x : ℝ} (h : x ∈ Ioo (-ε) ε) : (x : ℂ) ∈ hdk ε :=
  ⟨by simp, by rw [Complex.norm_real]; exact abs_lt.2 h⟩

theorem closure_hdk {r ε : ℝ} (h : r < ε) : closure (halfDisk r) ⊆ hdk ε := fun z hz => by
  have h1 := closure_hCap r (by rwa [hCap_pts])
  exact ⟨h1.1, h1.2.trans_lt h⟩

theorem read_shift {e : PlaneRay} (hf : N29_7Fin.Fine e) (p : Seed) {s : ℝ} {y : ℂ} (hy : y ∈ H) :
    N29_8Fin.reading e p s (y + 2 * π) = N29_8Fin.reading e p s y + p.r := by
  have h1 : Psi e s (y + 2 * π) = Psi e s y - 2 * π * Complex.I := by simpa using N29_7Fin.Psi_period e s y 1
  have h2 : Lam e s (y + 2 * π, y + 2 * π) = Lam e s (y, y) := by
    simpa using N29_7Fin.lam_shift hf.gen 1 (p := (y, y)) (Or.inl ⟨hy, hy⟩)
  have h3 : Complex.exp (Psi e s y - 2 * π * Complex.I) = Complex.exp (Psi e s y) := by
    rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp
  unfold N29_8Fin.reading
  rw [h2, h1, h3]
  have h4 : (Psi e s y - 2 * π * Complex.I).im = (Psi e s y).im - 2 * π := by simp
  have h5 : (Psi e s y - 2 * π * Complex.I).re = (Psi e s y).re := by simp
  rw [h4, h5]
  unfold Seed.A fullTurn
  have hp := Real.pi_pos.ne'
  field_simp
  ring

namespace BankArc
variable {e : PlaneRay} {s ε : ℝ} {F : ℂ → ℂ} {T : ℂ → ℂ → ℝ} {Θ : ℂ → ℝ} {τ : ℝ → ℝ} {n : ℤ} {d : Side}

theorem exists_factor (B : BankArc e s ε F T Θ τ n d) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (halfDisk ε) ∧ MapsTo g (halfDisk ε) H ∧ ContinuousOn g (hdk ε) ∧
      (∀ z ∈ hdk ε, Psi e s (g z) = F z ∧ Vis e s (g z)) ∧ ∀ x ∈ Ioo (-ε) ε, (g (x : ℂ)).im = 0 := by
  refine half_chart B.fine.gen B.pos B.diff B.cont B.out fun x hx h => ?_
  rw [B.wall x hx, N29_7Fin.exp_deck', B.fine.exp] at h
  exact connectedComponentIn_subset _ _ h (mem_image_of_mem pt (mem_insert_of_mem _ ⟨τ x, (B.told x hx).le, rfl⟩))

variable (B : BankArc e s ε F T Θ τ n d) {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g (halfDisk ε)) (hgm : MapsTo g (halfDisk ε) H)
  (hgc : ContinuousOn g (hdk ε)) (hgv : ∀ z ∈ hdk ε, Psi e s (g z) = F z ∧ Vis e s (g z))
  (hgr : ∀ x ∈ Ioo (-ε) ε, (g (x : ℂ)).im = 0)
include B hgv

theorem fac_inj : InjOn g (hdk ε) := fun z hz w hw h =>
  B.inj hz hw (by rw [← (hgv z hz).1, ← (hgv w hw).1, h])

theorem fac_tp {z w : ℂ} (hz : z ∈ hdk ε) (hw : w ∈ hdk ε) (h : z ≠ w) : (g z, g w) ∈ Tp e s :=
  Or.inr ⟨(hgv z hz).2, (hgv w hw).2, fun he => h (B.inj hz hw (by
    rw [← (hgv z hz).1, ← (hgv w hw).1]; exact he))⟩

include hgd hgm hgc hgr in
/-- The factor increases along the real segment. -/
theorem fac_mono : StrictMonoOn (fun x : ℝ => (g x).re) (Ioo (-ε) ε) := by
  have hsub : H ∩ ball ((0 : ℝ) : ℂ) ε ⊆ halfDisk ε := fun z hz => ⟨hz.1, by simpa using hz.2⟩
  have hhd : ∀ x : ℝ, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) ε → x ∈ Ioo (-ε) ε := fun x hx => by
    rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real] at hx; exact abs_lt.1 hx
  have hlim : ∀ x : ℝ, x ∈ Ioo (-ε) ε → Tendsto g (𝓝[H ∩ ball ((0 : ℝ) : ℂ) ε] (x : ℂ)) (𝓝 (g x)) := fun x hx =>
    (hgc x (mem_hdk hx)).mono_left (nhdsWithin_mono _ fun z hz => N27_1Fin.half_hdk (hsub hz))
  obtain ⟨G, hG, hGe⟩ := exists_flat_ext (φ := g) B.pos (hgd.mono hsub)
    ((B.fac_inj hgv).mono fun z hz => N27_1Fin.half_hdk (hsub hz)) (fun z hz => hgm (hsub hz)) fun t ht => by
      rw [inter_comm]
      have h1 := (Complex.continuous_im.tendsto _).comp (hlim t (hhd t ht))
      rwa [hgr t (hhd t ht)] at h1
  have hbx : ∀ x : ℝ, x ∈ Ioo (-ε) ε → (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) ε := fun x hx => by
    rw [Complex.ofReal_zero, mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx
  have hGr : ∀ x ∈ Ioo (-ε) ε, G x = g x := fun x hx => by
    have h1 : Tendsto G (𝓝[H ∩ ball ((0 : ℝ) : ℂ) ε] (x : ℂ)) (𝓝 (G x)) :=
      (hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hbx x hx))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : (𝓝[H ∩ ball ((0 : ℝ) : ℂ) ε] (x : ℂ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨hbx x hx, N27_1Fin.real_closure_H x⟩
    exact tendsto_nhds_unique h1 ((hlim x hx).congr' (eventually_mem_nhdsWithin.mono fun z hz => (hGe hz).symm))
  have hder : ∀ x ∈ Ioo (-ε) ε, HasDerivAt (fun x : ℝ => (G x).re) (deriv G x).re x := fun x hx =>
    ((hG.diff.differentiableAt (isOpen_ball.mem_nhds (hbx x hx))).hasDerivAt).real_of_complex
  have h3 : StrictMonoOn (fun x : ℝ => (G x).re) (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun x hx => (hder x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ioo] at hx
    rw [(hder x hx).deriv]
    exact (hG.pos x (hbx x hx)).2
  exact h3.congr fun x hx => by simp only [hGr x hx]

include hgd hgm hgc hgr in
/-- The canonical argument along the arc. -/
theorem lam_wall {u v : ℝ} (hu : u ∈ Ioo (-ε) ε) (hv : v ∈ Ioo (-ε) ε) (huv : u < v) :
    Lam e s (g u, g v) = d.select (arc e (τ u) (τ v)) (arc e (τ v) (τ u) - π) := by
  have hlt : (g u).re < (g v).re := B.fac_mono hgd hgm hgc hgv hgr hu hv huv
  have hne : (u : ℂ) ≠ v := by exact_mod_cast huv.ne
  have hp := B.fac_tp hgv (mem_hdk hu) (mem_hdk hv) hne
  obtain ⟨a1, a2⟩ := hgv u (mem_hdk hu)
  obtain ⟨b1, b2⟩ := hgv v (mem_hdk hv)
  have hm := B.mono
  have hw := B.wall
  cases d with
  | left =>
    have hm' : StrictMonoOn τ (Ioo (-ε) ε) := hm
    show _ = arc e (τ u) (τ v)
    rw [N29_7Fin.Lam_old B.fine (hm' hu hv huv) (B.told v hv).le a2 b2
      (by rw [a1, hw u hu]; exact N29_7Fin.deck_zero' _) (by rw [b1, hw v hv]; exact N29_7Fin.deck_zero' _),
      N29_7Fin.arg_real_pos (hgr u hu) (hgr v hv) hlt, sub_zero]
  | right =>
    have hm' : StrictAntiOn τ (Ioo (-ε) ε) := hm
    show _ = arc e (τ v) (τ u) - π
    have hval : ∀ x ∈ Ioo (-ε) ε, Psi e s (g x + 2 * π * (1 : ℤ)) = e.tipLog (τ x) := by
      intro x hx
      rw [N29_7Fin.Psi_period, (hgv x (mem_hdk hx)).1, hw x hx]
      show deck 1 _ - _ = _
      simp only [deck, fullTurn]; push_cast; ring
    have h1 := N29_7Fin.lam_shift B.fine.gen 1 hp
    have h2 := N29_7Fin.lam_symm B.fine.gen (N29_7Fin.tp_shift hp 1)
    simp only [Prod.swap_prod_mk] at h1 h2
    rw [← h1, ← h2, N29_7Fin.Lam_old B.fine (hm' hu hv huv) (B.told u hu).le (N29_7Fin.vis_period b2 1)
      (N29_7Fin.vis_period a2 1) (hval v hv) (hval u hu),
      show g u + 2 * π * (1 : ℤ) - (g v + 2 * π * (1 : ℤ)) = g u - g v by ring,
      N29_7Fin.arg_real_neg (hgr u hu) (hgr v hv) hlt]

include hgc in
/-- The lift of the divided differences of the factor. -/
theorem fac_lift {r : ℝ} (hr : r < ε) :
    PairLift (closure (halfDisk r)) g fun z w => T z w - Lam e s (g z, g w) - n * fullTurn := by
  have hs := closure_hdk hr
  constructor
  · refine ((B.turn.1.mono fun p hp => ⟨hs hp.1, hs hp.2.1, hp.2.2⟩).sub ?_).sub continuousOn_const
    refine (Lam_spec B.fine.gen s).cont.comp (f := fun p : ℂ × ℂ => (g p.1, g p.2)) ?_
      fun p hp => B.fac_tp hgv (hs hp.1) (hs hp.2.1) hp.2.2
    exact (hgc.comp continuousOn_fst fun p hp => hs hp.1).prodMk (hgc.comp continuousOn_snd fun p hp => hs hp.2.1)
  · intro z hz w hw hzw
    have hz' := hs hz
    have hw' := hs hw
    have hp := B.fac_tp hgv hz' hw' hzw
    constructor
    · have h1 := N29_7Fin.argOf_div (B.turn.2 z hz' w hw' hzw).1 ((Lam_spec B.fine.gen s).arg _ hp)
      have h4 : g w ≠ g z := fun h => hzw (B.fac_inj hgv hw' hz' h).symm
      rw [dslope_of_ne _ h4, slope_def_field, (hgv z hz').1, (hgv w hw').1] at h1
      have h5 : F w - F z ≠ 0 := sub_ne_zero.2 fun h => hzw (B.inj hw' hz' h).symm
      have h6 : g w - g z ≠ 0 := sub_ne_zero.2 h4
      have h7 : w - z ≠ 0 := sub_ne_zero.2 (Ne.symm hzw)
      rw [show (F w - F z) / (w - z) / ((F w - F z) / (g w - g z)) = (g w - g z) / (w - z) by field_simp] at h1
      have h8 := (N29_1.argOf_add_int_mul (-n)).2 h1
      convert h8 using 1
      push_cast; ring
    · have h1 : Lam e s (g w, g z) = Lam e s (g z, g w) := N29_7Fin.lam_symm B.fine.gen hp
      simp only [(B.turn.2 z hz' w hw' hzw).2, h1]

omit hgv in
/-- **The exterior mean along the arc.** -/
theorem read {p : Seed} (hp : p.good) :
    (∃ θ ρ : ℝ, 0 < ρ ∧ (∀ w ∈ H ∩ ball (θ : ℂ) ρ, ∃ z ∈ halfDisk ε, Psi e s w = F z) ∧
      ∃ g : ℂ → ℂ, Tendsto g (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[H] (θ : ℂ)) ∧ ∀ z ∈ halfDisk ε, Psi e s (g z) = F z) ∧
    Tendsto (fun z => e.extMean p s (Complex.exp (F z)) - (p.A + p.σ) * (F z).im - p.b * (F z).re - p.σ * Θ z)
      (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (d.select (-lam p.q) (lam p.q - p.r) - p.σ * (n * fullTurn))) := by
  obtain ⟨g, hgd, hgm, hgc, hgv, hgr⟩ := B.exists_factor
  have hε := B.pos
  have hr : ε / 2 < ε := by linarith
  have hr0 : 0 < ε / 2 := by linarith
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hsub : halfDisk (ε / 2) ⊆ halfDisk ε := fun z hz => ⟨hz.1, ball_subset_ball hr.le hz.2⟩
  have hIo : ∀ t : ℝ, |t - 0| < ε / 2 → t ∈ Ioo (-ε) ε := fun t ht => by
    rw [sub_zero] at ht; exact abs_lt.1 (ht.trans hr)
  have hcl := closure_hdk hr
  obtain ⟨R, hR⟩ : ∃ R, ∀ z ∈ closure (halfDisk (ε / 2)), ‖g z‖ ≤ R := by
    have hK : IsCompact (closure (halfDisk (ε / 2))) := by
      refine (isBounded_ball.subset inter_subset_right : Bornology.IsBounded (halfDisk (ε / 2))).isCompact_closure
    exact hK.exists_bound_of_continuousOn (hgc.mono hcl)
  have hdiag : ∀ z ∈ halfDisk (ε / 2), Tendsto (fun w => T z w - Lam e s (g z, g w) - n * fullTurn) (𝓝[≠] z)
      (𝓝 (Θ z - Lam e s (g z, g z) - n * fullTurn)) := fun z hz => by
    have hz' := hsub hz
    have hH := hgm hz'
    have h1 : ContinuousAt (Lam e s) (g z, g z) := ((Lam_spec B.fine.gen s).cont.mono (N29_7Fin.Tp_prod e s)).continuousAt
      ((isOpen_H.prod isOpen_H).mem_nhds ⟨hH, hH⟩)
    have h2 : ContinuousAt g z := hgd.continuousOn.continuousAt ((isOpen_H.inter isOpen_ball).mem_nhds hz')
    have h3 : Tendsto (fun w => Lam e s (g z, g w)) (𝓝[≠] z) (𝓝 (Lam e s (g z, g z))) :=
      (h1.tendsto.comp (tendsto_const_nhds.prodMk_nhds h2.tendsto)).mono_left nhdsWithin_le_nhds
    exact ((B.diag z hz').sub h3).sub_const _
  obtain ⟨⟨ρ, hρ, hcov⟩, hlim⟩ := chart_flat (r₂ := R + 1) (y := 0) (hgd.mono hsub)
    ((B.fac_inj hgv).mono fun z hz => N27_1Fin.half_hdk (hsub hz)) (hgc.mono hcl)
    (fun z hz => ⟨hgm (hsub hz), mem_ball_zero_iff.2 (by linarith [hR z (subset_closure hz)])⟩)
    (B.fac_lift hgc hgv hr) hdiag hr0 (fun t ht => ⟨by rwa [sub_zero] at ht, hgr t (hIo t ht)⟩) (by
      have key : ∀ u v : ℝ, u ∈ Ioo (-ε) ε → v ∈ Ioo (-ε) ε → u < v →
          T u v - Lam e s (g u, g v) - n * fullTurn = 0 := fun u v hu hv huv => by
        rw [B.lam_wall hgd hgm hgc hgv hgr hu hv huv, B.index u hu v hv huv]; ring
      intro u v hu hv huv
      rcases lt_or_gt_of_ne huv with h | h
      · exact key u v (hIo u hu) (hIo v hv) h
      · have hne : (u : ℂ) ≠ v := by exact_mod_cast huv
        have h1 := (B.turn.2 u (mem_hdk (hIo u hu)) v (mem_hdk (hIo v hv)) hne).2
        have h2 : Lam e s (g v, g u) = Lam e s (g u, g v) :=
          N29_7Fin.lam_symm B.fine.gen (B.fac_tp hgv (mem_hdk (hIo u hu)) (mem_hdk (hIo v hv)) hne)
        have h3 := key v u (hIo v hv) (hIo u hu) h
        show T u v - Lam e s (g u, g v) - n * fullTurn = 0
        rw [h1, ← h2]; exact h3)
  set θ := (g ((0 : ℝ) : ℂ)).re with hθ
  have hθv : g ((0 : ℝ) : ℂ) = (θ : ℂ) := Complex.ext rfl (hgr 0 h0)
  have hhalf : halfDisk ε ∈ 𝓝[H] ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero]; exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hε)
  have hgt : Tendsto g (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[H] (θ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hθv]
      have h1 : Tendsto g (𝓝[halfDisk ε] ((0 : ℝ) : ℂ)) (𝓝 (g ((0 : ℝ) : ℂ))) :=
        (hgc _ (mem_hdk h0)).mono_left (nhdsWithin_mono _ fun z hz => N27_1Fin.half_hdk hz)
      exact h1.mono_left (nhdsWithin_le_iff.2 hhalf)
    · filter_upwards [hhalf] with z hz using hgm hz
  refine ⟨⟨θ, ρ, hρ, fun w hw => ?_, g, hgt, fun z hz => (hgv z (N27_1Fin.half_hdk hz)).1⟩, ?_⟩
  · obtain ⟨z, hz, h⟩ := hcov w hw
    exact ⟨z, hsub hz, by rw [← h]; exact (hgv z (N27_1Fin.half_hdk (hsub hz))).1⟩
  -- the place of the arc
  have hmon := B.fac_mono hgd hgm hgc hgv hgr
  have hre : ∀ x ∈ Ioo (-ε) ε, (((g x).re : ℝ) : ℂ) = g x := fun x hx => N29_7Fin.ofReal_re_of (hgr x hx)
  have hrc : ContinuousOn (fun x : ℝ => (g x).re) (Ioo (-ε) ε) := Complex.continuous_re.comp_continuousOn
    (hgc.comp Complex.continuous_ofReal.continuousOn fun x hx => mem_hdk hx)
  have hread : Tendsto (N29_8Fin.reading e p s ∘ g) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 (d.select (-lam p.q) (lam p.q - p.r))) := by
    have hm := B.mono
    have hw := B.wall
    cases d with
    | left =>
      have hm' : StrictMonoOn τ (Ioo (-ε) ε) := hm
      have hpl := N29_7Fin.Arc.right (τ := τ) (y := fun x => (g x).re) B.fine ⟨hrc, hmon, B.tcont, hm'.injOn, fun x hx => (B.told x hx).le,
        fun x hx => by rw [hre x hx]; exact (hgv x (mem_hdk hx)).2,
        fun x hx => by rw [hre x hx, (hgv x (mem_hdk hx)).1, hw x hx]; rfl⟩ hm' h0
      exact (N29_8Fin.reading_left B.fine.gen hp (s := s) (θ := θ) (by
        unfold PlaneRay.V at hpl; constructor <;> linarith [hpl.1, hpl.2])).comp hgt
    | right =>
      have hm' : StrictAntiOn τ (Ioo (-ε) ε) := hm
      have hpl := N29_7Fin.Arc.left (τ := τ) (y := fun x => (g x).re) B.fine ⟨hrc, hmon, B.tcont, hm'.injOn, fun x hx => (B.told x hx).le,
        fun x hx => by rw [hre x hx]; exact (hgv x (mem_hdk hx)).2,
        fun x hx => by rw [hre x hx, (hgv x (mem_hdk hx)).1, hw x hx]; rfl⟩ hm' h0
      have h1 := N29_8Fin.reading_right B.fine.gen hp (s := s) (θ := θ + 2 * π) (by
        unfold PlaneRay.V at hpl; constructor <;> linarith [hpl.1, hpl.2])
      have hsh : Tendsto (fun z => g z + 2 * π) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝[H] ((θ + 2 * π : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · push_cast
          exact (hgt.mono_right nhdsWithin_le_nhds).add_const _
        · filter_upwards [hhalf] with z hz
          have h1 : 0 < (g z).im := hgm hz
          change 0 < (g z + 2 * π).im
          simpa using h1
      refine ((h1.comp hsh).sub_const p.r).congr' ?_
      filter_upwards [hhalf] with z hz
      simp only [Function.comp_apply]
      rw [read_shift B.fine p (hgm hz)]; ring
  have h2 := (hread.sub (hlim.const_mul p.σ)).sub_const (p.σ * (n * fullTurn))
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hhalf] with z hz
  simp only [Function.comp_apply]
  unfold N29_8Fin.reading
  rw [(hgv z (N27_1Fin.half_hdk hz)).1]; ring

end BankArc

end IGBlueprint.Lib.N27_6Fin
