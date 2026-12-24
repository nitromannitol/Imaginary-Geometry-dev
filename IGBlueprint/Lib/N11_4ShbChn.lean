import IGBlueprint.Lib.N11_4SchTop
import IGBlueprint.Lib.N11_4SqtFrm
import IGBlueprint.Lib.N11_4ShbDef

/-! # Node 11.4, the middle of a walk: `ChainPart` with `LawPartA` in place of `LawPart`

The text of `Lib/N11_4SchRoot` with one more lemma, `lvl`: almost every path of the rule after `j` strokes has `j` strokes. `chain_of`: one strand.
`chainPart_ofA`: **`ChainPart AdmUsedK i k p` from the parts of `N11_4SchPar`, with `LawPartA` for `LawPart`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Ready Stroke Follow BorelPt Over strokeLaw ChainOK ChainPart wal wnd)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd res_dummy)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good)
open Strand (Based)

variable {A : Scheme}

/-- What the parts say about one strand. -/
structure Given' (Φ : Strand A) (n : ℕ) (B : ℝ) (N₀ : ℕ) (B₀ : ℝ) : Prop where
  bed : ∃ G : Set (Curve × Curve), Ana G ∧ (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, (x, y) ∈ G) ∧
    ∀ x y w φ, (x, y) ∈ G → x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → BedOf Φ x y w φ → Bd Φ w φ n B x y
  ready : ∀ x y w φ u m z, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → Live Φ w φ x y u m z → Ready Φ N₀ B₀ z
  next : ∀ x y w φ u m z σ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → Live Φ w φ x y u m z →
    Stroke Φ z σ → Rests Φ w φ (way u (m.join σ)) → (Boxed Φ.i Φ.a Φ.u → N11_4Sdj.ThinAt Φ.a (Φ.h Φ.a - 40 * Φ.L) (way u (m.join σ))) →
    0 ≤ r₀ → fp (sd Φ) φ r₀ = σ.finish → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let m' := (m.join σ).join (leg (sd Φ) φ r₀ r₁)
    Keep Φ y u m' → ∃ z', Live Φ w φ x y u m' z'
  first : ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ → fp (sd Φ) φ r₁ ∉ Φ.V Φ.b →
    let u := Φ.front (leg (sd Φ) φ 0 r₀)
    Keep Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Live Φ w φ x y u (leg (sd Φ) φ r₀ r₁) z
  idle : ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
    fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ →
    let u := Φ.front (leg (sd Φ) φ 0 r₀)
    Over Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Ready Φ N₀ B₀ z ∧ z.μ = .idle ∧ z.x = x ∧ z.y = y ∧ z.u = u ∧ z.m = leg (sd Φ) φ r₀ r₁
  rule : ∀ G w φ f, Fam Φ n B G w φ f → Ana (envS Φ G w φ) → ∃ (r : Rule Ref) (F : Set (Ref × Curve)), RuleOK Φ G w φ r F
  back : ∀ G w φ f, Fam Φ n B G w φ f → Ana (envS Φ G w φ) → ∀ r F, RuleOK Φ G w φ r F →
    Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ ∃ j, Hist Φ r q.1 j q.2} ∧ ∃ b : N11_4Sdm.Back r, ∀ y ∈ envS Φ G w φ,
      (∀ j m, Hist Φ r y j m → b.cnt (see y, m) = j) ∧
      ∀ j m σ, Hist Φ r y j m → m.finish ∉ Φ.V Φ.b → Keep Φ (resY Φ.i y.1) y.2 m → Cut Φ (resX y.1) (resY Φ.i y.1) y.2 m σ →
        b.prv (see y, r.nx ((see y, m), σ)) = (m, σ)
  law : ∀ G w φ f, Fam Φ n B G w φ f → ∀ (r : Rule Ref) (F : Set (Ref × Curve)) (hF : RuleOK Φ G w φ r F) (S : Env × Curve → Pt)
    (St : Kernel (Env × Curve) Curve) [IsFiniteKernel St], (∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) →
    (∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z)) →
    (∀ j, Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2}) → Ana (ptS Φ G w φ r) →
    (∀ y ∈ envS Φ G w φ, ∀ j, ∀ᵐ m ∂(r.pull see meas_see).run St j y, Hist Φ r y j m ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r)) →
    (∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, ∀ᵐ u ∂Φ.law₀ x y, (Φ.view x y, u) ∈ envS Φ G w φ) ∧
    ∃ N : ℕ, ∀ x ∈ Φ.mids false, ∀ᵐ y ∂Φ.pre x, Φ.law₁ x y = Φ.law₀ x y ⊗ₘ
      ((r.pull see meas_see).tot St N (measurableSet_preimage ((meas_see.comp measurable_fst).prodMk measurable_snd) hF.mF)).comap
        (Prod.mk (Φ.view x y)) measurable_prodMk_left

/-- The wall and the chart, with the good first walks. -/
theorem fam_of {Φ : Strand A} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {n : ℕ} {B : ℝ} {N₀ : ℕ} {B₀ : ℝ} (D : Given' Φ n B N₀ B₀) :
    ∃ G w φ f, Fam Φ n B G w φ f := by
  obtain ⟨G₀, w, φ, f, aG₀, mw, mf, hE, hBed⟩ := N11_4Sge.envStep Φ T.hk T.hp T.one T.geo T.big
  obtain ⟨G₁, aG₁, h1, h2⟩ := D.bed
  refine ⟨G₀ ∩ G₁, w, φ, f, aG₀.inter aG₁, mw, mf, fun x hx => ?_, fun v hv => ?_⟩
  · filter_upwards [hE x hx, h1 x hx] with y a b
    exact ⟨⟨a.1, b⟩, a.2⟩
  · obtain ⟨h3, h4, h5, -⟩ := id hv
    have h := hBed _ _ h5.1 h3 h4 (res_dummy v)
    rw [view_good hv] at h
    exact ⟨h2 _ _ _ _ h5.2 h3 h4 (res_dummy v) h.1, h.2⟩

/-- **Almost every path of the rule after `j` strokes** has `j` strokes. -/
theorem lvl {Φ : Strand A} {n : ℕ} {B : ℝ} {N₀ : ℕ} {B₀ : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap}
    {f : View × Sph → Sph} {r : Rule Ref} {F : Set (Ref × Curve)} {S : Env × Curve → Pt} {Gs : Set ((Env × Curve) × Curve)}
    {St : Kernel (Env × Curve) Curve} [IsFiniteKernel St] (H : N11_4Sch.Setup Φ n B N₀ B₀ G w φ f r F S Gs St) (b : N11_4Sdm.Back r) {y : Env}
    (hy : y ∈ envS Φ G w φ) (hb : ∀ j m, Hist Φ r y j m → b.cnt (see y, m) = j) (j : ℕ) :
    ∀ᵐ m ∂(r.pull see meas_see).run St j y, Hist Φ r y j m ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r) := by
  have key : ∀ᵐ m ∂(r.pull see meas_see).run St j y, b.cnt (see y, m) = j := by
    have mc : Measurable fun m : Curve => b.cnt (see y, m) := b.mcnt.comp measurable_prodMk_left
    induction j with
    | zero =>
      have e1 : (r.pull see meas_see).run St 0 y = Measure.dirac (r.ini (see y)) := Kernel.deterministic_apply _ _
      rw [e1]
      exact (ae_dirac_iff (measurableSet_eq_fun mc measurable_const)).2 (hb 0 _ .zero)
    | succ j ih =>
      have mB : MeasurableSet {m : Curve | ¬b.cnt (see y, m) = j + 1} := (measurableSet_eq_fun mc measurable_const).compl
      refine ((r.pull see meas_see).run_succ_set St j y mB).trans ?_
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [ih, H.live hy j] with m h1 h2
      obtain ⟨⟨j', h3⟩, h4⟩ := h2
      have e3 : j' = j := (hb _ _ h3).symm.trans h1
      by_cases hl : (see y, m) ∈ r.Lv
      · have hV := h4 hl
        have e : (r.pull see meas_see).step St (y, m) = (strokeLaw Φ (S (y, m))).map fun σ => r.nx ((see y, m), σ) := by
          rw [← H.ker _ hV]
          exact (r.pull see meas_see).step_live St (z := (y, m)) hl
        have m0 : Measurable fun σ : Curve => r.nx ((see y, m), σ) := r.mnx.comp measurable_prodMk_left
        rw [e, Measure.map_apply m0 mB]
        refine measure_mono_null (fun σ hσ => ?_) (H.full (y, m) hV)
        intro hG
        have h5 := H.arcs _ hG
        obtain ⟨j'', h6, -, -, -, h7⟩ := H.hist (q := (y, m)) h5.1 h5.2.1
        exact hσ ((hb _ _ h7).trans (congrArg (· + 1) ((hb _ _ h6).symm.trans h1)))
      · have e : (r.pull see meas_see).step St (y, m) = 0 := (r.pull see meas_see).step_dead St (z := (y, m)) hl
        rw [e]; rfl
  filter_upwards [key, H.live hy j] with m h1 h2
  obtain ⟨⟨j', h3⟩, h4⟩ := h2
  exact ⟨(hb _ _ h3).symm.trans h1 ▸ h3, h4⟩

/-- **The chain of the strokes for one strand.** -/
theorem chain_of (hC : CodeStep) (hK : KerStep) (hW : WholeStep) {Φ : Strand A} {Dm : ℝ} (T : N11_4Sch.Site Φ Dm) {n : ℕ} {B : ℝ} {N₀ : ℕ} {B₀ : ℝ}
    (D : Given' Φ n B N₀ B₀) : ∃ (r : Rule Ref) (b : N11_4Sdm.Back r) (St : Kernel (Env × Curve) Curve) (_ : IsFiniteKernel St) (E : Set Env)
      (V : Set (Env × Curve)) (Gs : Set ((Env × Curve) × Curve)) (S : Env × Curve → Pt) (N : ℕ) (F : Set (Ref × Curve)),
      ChainOK Φ N₀ B₀ r b St E V Gs S N F := by
  obtain ⟨G, w, φ, f, fam⟩ := fam_of T D
  obtain ⟨aL, aE, S, sel, bS⟩ := hC Φ Dm T n B G w φ f fam
  obtain ⟨r, F, rule⟩ := D.rule G w φ f fam aE
  obtain ⟨aH, b, hb⟩ := D.back G w φ f fam aE r F rule
  have rdy : ∀ q ∈ liveS Φ G w φ, Ready Φ N₀ B₀ (S q) := fun q hq =>
    D.ready _ _ _ _ _ _ _ hq.1.1 hq.1.2.1 (res_dummy _) (fam.bed _ hq.1).1 (sel q hq)
  have aV : Ana (ptS Φ G w φ r) := by
    have m : Measurable fun q : Env × Curve => (see q.1, q.2) := (meas_see.comp measurable_fst).prodMk measurable_snd
    refine (congrArg Ana (Set.ext fun q => ?_)).mp (aL.inter (aH.inter (m r.mLv).ana))
    exact ⟨fun h => ⟨h.1, h.2.1.1, h.2.2, h.2.1.2⟩, fun h => ⟨h.1, ⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩⟩
  have bV : BorelPt (ptS Φ G w φ r) S := by
    obtain ⟨⟨c, mc, hc⟩, ⟨w', mw, hw⟩, g, mg, hg⟩ := bS
    exact ⟨⟨c, mc, fun q hq => hc q hq.1⟩, ⟨w', mw, fun q hq => hw q hq.1⟩, g, mg, fun q hq => hg q hq.1⟩
  obtain ⟨St, fSt, hSt⟩ := hK Φ Dm T N₀ B₀ (Env × Curve) (ptS Φ G w φ r) S aV bV fun z hz => ⟨rdy z hz.1, not_idle (sel z hz.1)⟩
  obtain ⟨Gs, aG, harcs, hfull⟩ := hW Φ Dm T n B G w φ f fam N₀ B₀ (ptS Φ G w φ r) S aV bV fun z hz => ⟨hz.1.1, sel z hz.1, rdy z hz.1⟩
  have H : N11_4Sch.Setup Φ n B N₀ B₀ G w φ f r F S Gs St := ⟨fam, aL, aE, rule, aH, sel, rdy, hSt, aG, harcs, hfull, D.first, D.next⟩
  have aL : ∀ j, Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2} := fun j => by
    have m : Measurable fun q : Env × Curve => (see q.1, q.2) := (meas_see.comp measurable_fst).prodMk measurable_snd
    refine (congrArg Ana (Set.ext fun q => ?_)).mp (aH.inter (measurableSet_eq_fun (b.mcnt.comp m) (measurable_const (a := j))).ana)
    exact ⟨fun ⟨⟨h1, j', h2⟩, h3⟩ => ⟨h1, ((hb _ h1).1 _ _ h2).symm.trans h3 ▸ h2⟩, fun h => ⟨⟨h.1, j, h.2⟩, (hb _ h.1).1 _ _ h.2⟩⟩
  obtain ⟨l1, N, l2⟩ := D.law G w φ f fam r F rule S St sel hSt aL aV fun y hy j => lvl H b hy (hb y hy).1 j
  refine ⟨r, b, St, fSt, envS Φ G w φ, ptS Φ G w φ r, Gs, S, N, F, ?_⟩
  exact {
    aE := aE
    aV := aV
    mF := rule.mF
    disj := rule.disj
    borel := bV
    ready := fun z hz => ⟨hz.2.1, hz.2.2.1, rdy z hz.1, not_idle (sel z hz.1), (H.env hz.1).2.2.1, (H.env hz.1).2.2.2.1⟩
    same := fun z hz z' hz' e => by
      obtain ⟨a1, a2, -⟩ := H.env hz.1
      obtain ⟨b1, b2, -⟩ := H.env hz'.1
      exact ⟨by rw [a1, b1, e], by rw [a2, b2, e]⟩
    ini := fun y m hz => H.mode hz
    stroke := hSt
    aG := aG
    arcs := fun q hq => ⟨(harcs q hq).1, (harcs q hq).2.1⟩
    firm := fun z hz _ hs => N11_4Sqt.live_firm T hz.1.1.1 hz.1.1.2.1 (fam.bed _ hz.1.1).1 (sel z hz.1) hs
    full := hfull
    follow := fun z hz σ hs => H.follow hz hs
    back := fun z hz σ hs => by
      obtain ⟨j, h1, h2, h3, h4, h5⟩ := H.hist hz hs
      obtain ⟨c1, c2⟩ := hb z.1 hz.2.1
      exact ⟨c2 j z.2 σ h1 h2 h3 h4, by rw [c1 _ _ h5, c1 _ _ h1]⟩
    ends := fun z hz σ hs hF => by
      obtain ⟨j, h1, h2, h3, h4, h5⟩ := H.hist hz hs
      rw [(H.env hz.1).2.1]
      exact (rule.arcs z.1 hz.2.1 _ _ h5).1 hF
    idle := fun y hy hF => H.idle D.idle hy hF
    law := l2
    live := fun x hx => (l1 x hx).mono fun y h => h.mono fun u hu => ⟨hu, fun j => (H.live hu j).mono fun m hm => hm.2⟩ }

/-- The parts of `ChainPart`, with `LawPartA`. -/
structure AllParts (i : Bool) (k : ℝ) (p : Profile) : Prop where
  bed : BedStep i k p
  ready : ReadyStep i k p
  next : NextStep i k p
  first : FirstStep i k p
  idle : IdleStep i k p
  code : CodeStep
  ker : KerStep
  whole : WholeStep
  rule : RuleStep i k p
  back : BackStep i k p
  law : LawPartA i k p

/-- **`ChainPart` from its parts.** -/
theorem chainPart_ofA {i : Bool} {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (P : AllParts i k p) :
    ChainPart N11_4Gek.AdmUsedK i k p := by
  obtain ⟨n, B, bed⟩ := P.bed hk hp h1
  filter_upwards [eventually_gt_atTop (0 : ℝ), bed hk hp h1, P.ready n B hk hp h1, P.next n B hk hp h1, P.first n B hk hp h1, P.idle n B hk hp h1,
    P.rule n B hk hp h1, P.back n B hk hp h1, P.law n B hk hp h1] with L hL q1 q2 q3 q4 q5 q6 q7 q8
  intro A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D1, q1⟩ := q1 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨c, D2, q2⟩ := q2 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D3, q3⟩ := q3 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D4, q4⟩ := q4 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨c', D5, q5⟩ := q5 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D6, q6⟩ := q6 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D7, q7⟩ := q7 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D8, q8⟩ := q8 A hA J₀ J₁ hB₀ hB₁ s
  let Ds : Finset ℝ := {D1, D2, D3, D4, D5, D6, D7, D8, 80 * L}
  have hDs : Ds.Nonempty := ⟨D1, by simp [Ds]⟩
  have le : ∀ d ∈ Ds, d ≤ Ds.max' hDs := fun d hd => Ds.le_max' d hd
  refine ⟨max c.1 c'.1, max c.2 c'.2, Ds.max' hDs, fun C D D₀ D₁ => ?_⟩
  intro Φ ok
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := hA.used.1.redraw.1
  have G : Geo Φ := N11_4Sdc.geo_of hv hB₀ hB₁ (le (80 * L) (by simp [Ds])) ok
  have hD : 40 * Φ.L < Φ.D := by
    have h2 : 80 * L ≤ D := (le (80 * L) (by simp [Ds])).trans ok.deep
    show 40 * L < D
    linarith
  have T : N11_4Sch.Site Φ (Ds.max' hDs) := ⟨hk, hp, h1, G, hD, hB₀, hB₁, ok⟩
  have t : ∀ d ∈ Ds, N11_4Sch.Site Φ d := fun d hd => T.mono (le d hd)
  refine chain_of P.code P.ker P.whole T (n := n) (B := B) ?_
  exact {
    bed := q1 C D D₀ D₁ (t D1 (by simp [Ds]))
    ready := fun x y w φ u m z a1 a2 a3 a4 a5 =>
      Ready.mono (q2 C D D₀ D₁ (t D2 (by simp [Ds])) x y w φ u m z a1 a2 a3 a4 a5) (le_max_left _ _) (le_max_left _ _)
    next := q3 C D D₀ D₁ (t D3 (by simp [Ds]))
    first := q4 C D D₀ D₁ (t D4 (by simp [Ds]))
    idle := fun b x y w φ r₀ r₁ a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
      obtain ⟨z, h1, h2⟩ := q5 C D D₀ D₁ (t D5 (by simp [Ds])) b x y w φ r₀ r₁ a1 a2 a3 a4 a5 a6 a7 a8 a9
      exact ⟨z, Ready.mono h1 (le_max_right _ _) (le_max_right _ _), h2⟩
    rule := q6 C D D₀ D₁ (t D6 (by simp [Ds]))
    back := q7 C D D₀ D₁ (t D7 (by simp [Ds]))
    law := q8 C D D₀ D₁ (t D8 (by simp [Ds])) }

end IGBlueprint.Lib.N11_4Shb
