import IGBlueprint.Lib.N27_3FinLine

/-!
# Node 27.3: the code of a gate line is the reading of the field, at one stopped ray

`Spot.fibre`: at a stopped ray, for almost every sample of the gate, the code of the gate line seen in the chart
is the reading of every field which looks like the sample in the chart, and the line leaves the region.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im
open IGBlueprint.Lib.N25_6Fin (fx tm)

/-- The second clause of the reader at one ray. -/
def Reads (k : ℝ) (U V : Window) (e : PlaneRay) (τ : ℝ) (D' D : Set ℂ) (R : (Ix → ℝ) → Cd) : Prop :=
  ∀ (o : Opening) (N : Nest), Seat V e τ (Seed.flow k 0 0).ρ o N →
    D' \ e.trace τ ⊆ phys (e.trace τ) o '' points N.inner.inside →
    ∀ (W : Window), points W = D \ e.trace τ →
    ∀ (B : Launch) (fi : ℂ → ℂ), B.valid N → o.model.matchesOn N k B → DifferentiableOn ℂ fi (points W) →
    MapsTo fi (points W) (points N.middle.inside) → (∀ z ∈ points W, phys (e.trace τ) o (fi z) = z) →
    ∀ᵐ w ∂paired k B.word,
      ccod (phys (e.trace τ) o) (e.η τ) D' (B.segment N w.1) =
        R (rd U W (pullAdd W fi (fun z => -tm (Seed.flow k 0 0) e τ o N (fi z)) (B.localField N k w.2)))

/-- What a sample of the gate says about one line. -/
structure Told (k : ℝ) (U : Window) (e : PlaneRay) (τ : ℝ) (z : ℂ) (C : GateChart) (x θ : ℝ) (L : Set ℂ)
    (D' D : Set ℂ) (R : (Ix → ℝ) → Cd) (c : Curve) (h₀ : HField) : Prop where
  inj : InjOn c.run (Ico 0 1)
  start : c.run 0 = pt x
  out : ∃ S ∈ Ioo (0 : ℝ) 1, (∀ t ∈ Ioc 0 S, value (c.run t) ∈ H) ∧ C.map (value (c.run S)) - z ∉ closure D'
  code : ∀ (Ob : Window) (h : Fld U), points Ob ⊆ H → L ∩ H ⊆ points Ob →
    coordField Ob C.map C.arg (chi k) h = restrictField Ob h₀ →
    kode (fun u => C.map u - z) D' c = R (readF (around U z) D (e.trace τ) (moveField (around U z) z (θ * chi k) h))

variable {k : ℝ} {V U : Window} {e : PlaneRay} {τ T : ℝ} {z : ℂ} {C : GateChart} {x : ℝ} {o : Opening} {c : ℝ}
  {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {m : ℤ}

/-- **The fibre statement at one stopped ray.** -/
theorem Spot.fibre (hk : flowing k) (S : Spot k V e τ T z C x o c G k₀ δ ℓ₁ ℓ₂ ℓ₃ m) {a d₁ d₂ : ℝ} (ha : 0 < a)
    (hd₁ : 0 < d₁) (h12 : d₁ < d₂) (hd₂ : d₂ < δ) {D' D : Set ℂ} (hD' : IsOpen D') (hD : IsOpen D)
    (htip : e.η τ ∈ D')
    (h1 : closure D' \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d₁ / 4))
    (h2 : D \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d₂ / 3)) (hU : U ≠ ⊤)
    (hDU : D ⊆ points (around U z)) {R : (Ix → ℝ) → Cd} (hR : Reads k (around U z) V e τ D' D R) {b : Steps}
    (hb : b.valid) {α θ : ℝ} {w : Word} (hord : w.ordered) (hcl : Clear w d₂)
    (hw : paired k (b.word k x α) = paired k w) (hα : -α * chi k = -θ * chi k + m * period k)
    (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H) (mC : MapsTo C.map H (points U))
    (hL : Lift H C.map C.arg) :
    ∀ᵐ h₀ ∂b.law, Told k U e τ z C x θ ((fun u => u + (x : ℂ)) '' closure (kcap (a + 3) (3 * d₂ / 4))) D' D R
      (b.line k x α h₀) h₀ := by
  have hd0 : 0 < d₂ := hd₁.trans h12
  have C' := S.fit.tip
  have n := self_nst C'.chart ha hd0 hd₂
  have hS := S.seat ha hd0 hd₂
  have hKc : IsClosed (e.trace τ) := (hull_trace S.hg S.hτ).comp.isClosed
  have h1' : closure D' \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d₂ / 4) :=
    h1.trans (image_mono (kcap_le le_rfl (by positivity) (by linarith)))
  let W : Window := ⟨D \ e.trace τ, hD.sdiff hKc⟩
  have hW : points W = D \ e.trace τ := rfl
  obtain ⟨fi, f1, f2, f3⟩ := S.back ha hd0 hd₂ (W := W) h2
  have hWU : W ≤ around U z := fun w hw => hDU hw.1
  have hmid : MapsTo (phys (e.trace τ) o) (points (inest G k₀ a d₂).middle.inside) (points (around U z)) := by
    intro p hp
    have hp' : p ∈ points (icap G k₀ (a + 1) (d₂ / 3)).inside := hp
    rw [points_cap C'.chart (by linarith) (by positivity) (by linarith)] at hp'
    obtain ⟨u, hu, rfl⟩ := hp'
    have := S.fit.eq u hu.1
    beta_reduce at this
    rw [N25_1Fin.mem_around, this, sub_add_cancel]
    exact mC ((N27_3K4.add_mem x).2 hu.1)
  have r1 := hR o _ hS (S.inner ha hd0 hd₂ (fun w hw => h1' ⟨subset_closure hw.1, hw.2⟩)) W hW
    (lch w G k₀ δ ℓ₃) fi (n.launch_valid S.fit.logs.d3 S.fit.logs.e3 (Clear.ready hord hd0 hcl))
    (n.launch_matches S.fit.logs.d3 S.fit.logs.e3 S.fit.logs.n3 hcl S.clear
      (fun w hw => S.small w (ball_subset_ball hd₂.le hw)) k) f1 f2 f3
  have htend := C'.tip_at S.hg S.hτ S.haw
  have r2 := N27_3K11.line_code hk C' S.fit.logs ha hd0 hd₂ hord hcl hD' h1' htend htip
  have r3 : ∀ᵐ w ∂paired k w, InjOn w.1.run (Ico 0 1) := by
    refine ae_of_ae_map measurable_fst.aemeasurable (p := fun c : Curve => InjOn c.run (Ico 0 1)) ?_
    rw [N15_6.paired_fst hk.1 hord]
    exact N9_4Fin.ae_inj ⟨hk.1, hk.2.le⟩ (Clear.ready hord hd0 hcl)
  -- the limit of the chart
  have hax : Continuous fun u : ℂ => u - (x : ℂ) := by fun_prop
  have hlim : Tendsto (fun u => C.map u - z) (𝓝[H] (x : ℂ)) (𝓝 (e.η τ)) := by
    have h3 : Tendsto (fun u : ℂ => u - (x : ℂ)) (𝓝[H] (x : ℂ)) (𝓝[H] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (N27_3K4.sub_mem x).2 hu⟩
      have := hax.tendsto (x : ℂ); rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (htend.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have := S.fit.eq (u - x) ((N27_3K4.sub_mem x).2 hu)
    show phys (e.trace τ) o (G (u - x)) = _
    rw [this, sub_add_cancel]
  have hQ : ContinuousOn (fun u => C.map u - z) H := dC.continuousOn.sub continuousOn_const
  have r4 := r1.and (r2.and (r3.and (N4_1.ae_paired_geom hk.1 hord)))
  rw [show (lch w G k₀ δ ℓ₃).word = w from rfl, ← hw] at r4
  filter_upwards [line_transfer hk hb r4]
    with h₀ ⟨c', hc, hr, ⟨S₀, hS₀, hup, hout, hcode⟩, hinj, hgeo⟩
  have h0 : c'.run 0 = pt 0 := hgeo.1
  obtain ⟨S', hS', hst, hup', hout', hcd⟩ := line_shift (x := x) h0 hS₀ hup hQ
    (P := fun u => phys (e.trace τ) o (G u)) S.fit.eq hout (e.η τ)
  rw [hc]
  refine ⟨line_inj hinj, hst, ⟨S', hS', hup', hout'⟩, fun Ob h hOb hsub hcf => ?_⟩
  rw [kode_eq hQ hlim hD' htip hS' hst hup' (fun h => hout' (subset_closure h)), ← hcd, ← hcode]
  refine hr.trans (congrArg R ?_)
  have h4 := S.push hk ha hd0 hd₂ w (U := U) hU hOb dC iC mC hL
    (fun v hv => hsub ⟨⟨v, hv.1, rfl⟩, (N27_3K4.add_mem x).2 hv.2⟩) hα hcf
  have h5 : (lch w G k₀ δ ℓ₃).localField (inest G k₀ a d₂) k
      (c', pullAdd hWin (fun y => y + (x : ℂ)) (fun _ => α * chi k) h₀).2 = _ := h4
  rw [h5, pull_back hWU (hS.conf S.hg S.hτ).1 (hS.conf S.hg S.hτ).2 hmid
    (hS.tm_cont (good_flow hk) rfl S.hg S.hτ) f1 f2 f3, readF_eq hWU hW]

end IGBlueprint.Lib.N27_3Fin
