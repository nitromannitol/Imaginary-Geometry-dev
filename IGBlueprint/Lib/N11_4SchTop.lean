import IGBlueprint.Lib.N11_4SchAsm
import IGBlueprint.Lib.N11_4SgeRoot
import IGBlueprint.Lib.N11_4ShwOnw

/-! # Node 11.4, the middle of a walk: `ChainPart` from its parts

`Setup.chain`: the clauses of `ChainOK` for one strand. `chainPart_of`: **`ChainPart AdmUsedK i k p` from the parts of `N11_4SchPar`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sch
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Ready Stroke Follow BorelPt Over strokeLaw ChainOK ChainPart wal wnd)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd res_dummy)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY view_good)
open Strand (Based)

variable {A : Scheme}

theorem Ready.mono {Φ : Strand A} {N N' : ℕ} {B B' : ℝ} {z : Pt} (h : Ready Φ N B z) (hN : N ≤ N') (hB : B ≤ B') : Ready Φ N' B' z :=
  { h with bounded := fun s => ⟨(h.bounded s).1.trans hN, fun r hr => ((h.bounded s).2 r hr).trans hB⟩ }

theorem Site.mono {Φ : Strand A} {D D' : ℝ} (h : Site Φ D') (hD : D ≤ D') : Site Φ D := { h with ok := { h.ok with deep := hD.trans h.ok.deep } }

section
variable {Φ : Strand A} {n : ℕ} {B : ℝ} {N₀ : ℕ} {B₀ : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap}
  {f : View × Sph → Sph} {r : Rule Ref} {F : Set (Ref × Curve)} {S : Env × Curve → Pt} {Gs : Set ((Env × Curve) × Curve)}
  {St : Kernel (Env × Curve) Curve}

theorem Setup.env (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {q : Env × Curve} (hq : q ∈ liveS Φ G w φ) :
    (S q).x = resX q.1.1 ∧ (S q).y = resY Φ.i q.1.1 ∧ (S q).env Φ = q.1 ∧ (S q).m = q.2 ∧ (S q).u = q.1.2 := by
  obtain ⟨e1, e2, e3, e4⟩ := (H.sel q hq).env
  refine ⟨e1, e2, ?_, e4, e3⟩
  unfold Pt.env
  rw [e1, e2, e3, view_good hq.1]

/-- After a stroke the path follows the flank. -/
theorem Setup.follow (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {q : Env × Curve} (hq : q ∈ ptS Φ G w φ r) {σ : Curve} (hs : Stroke Φ (S q) σ) :
    Follow Φ (S q) σ (r.nx ((see q.1, q.2), σ)) := by
  obtain ⟨-, e2, -, e4, -⟩ := H.env hq.1
  have hc := H.cut hq.1 hs
  have hE := hq.2.1
  unfold Follow
  rw [e4, e2]
  by_cases hV : σ.finish ∈ Φ.V Φ.b
  · exact Or.inl ⟨hV, H.rule.gate q.1 hE q.2 σ hV⟩
  · obtain ⟨-, h7, -⟩ | ⟨h7, -, h8, -⟩ := hc.stop
    · exact absurd h7 hV
    obtain ⟨r₀, r₁, h0, e0, hst, e⟩ := H.rule.foot q.1 hE q.2 σ h7 h8
    have D := (H.bd hE.1).bed
    have lf := leg_facts (sd Φ) (lane_of hE.1.1.1 D).chart.2 r₀ r₁
    have L := (H.ready q hq.1).lane
    rw [(H.env hq.1).1, e2] at L
    obtain ⟨φ', V, L, -⟩ := L
    exact Or.inr ⟨_, lf.1.trans e0, ⟨leg_wal hE.1.1.1 D h0 hst.le, N11_4Shw.onward_leg hE.1.1.1 D L h0 hst.le⟩, hV, e⟩

theorem Setup.mode (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St) {y : Env} {m : Curve} (hq : (y, m) ∈ ptS Φ G w φ r) :
    ((S (y, m)).μ = .fresh ↔ Boxed Φ.i Φ.a Φ.u ∧ m = r.ini (see y)) ∧
    (¬Boxed Φ.i Φ.a Φ.u → (r.ini (see y)).Prefix m ∧ (r.ini (see y)).trace ⊆ wal Φ (S (y, m)).y) := by
  have L := H.sel _ hq.1
  constructor
  · constructor
    · intro h
      rcases L.mode with ⟨-, h1, h2, -⟩ | ⟨h1, -⟩
      · exact ⟨h1, h2.trans (H.rule.box h1 y).symm⟩
      · rw [h] at h1; cases h1
    · rintro ⟨h1, h2⟩
      rcases L.mode with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · exact absurd ⟨h1, h2.trans (H.rule.box h1 y)⟩ h
  · intro hb
    have hE := hq.2.1
    refine ⟨H.ini hE hq.2.2.2.choose_spec, ?_⟩
    obtain ⟨r₀, h0, hW, hf, -⟩ := hE.2.2 hb
    obtain ⟨r₁, hs, e⟩ := H.rule.free hb y hE r₀ h0 hW hf
    rw [e, (H.env hq.1).2.1]
    exact leg_wal hE.1.1.1 (H.bd hE.1).bed h0 hs.le

/-- A walk which is over at the beginning follows the flank only. -/
theorem Setup.idle (H : Setup Φ n B N₀ B₀ G w φ f r F S Gs St)
    (I : ¬Boxed Φ.i Φ.a Φ.u → ∀ x y w φ r₀ r₁, x ∈ Φ.mids false → Before Φ y → (Φ.i = true → y = default) → Bd Φ w φ n B x y → 0 ≤ r₀ →
      fp (sd Φ) φ r₀ ∈ Φ.W Φ.a → (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) φ q ∉ Φ.W Φ.a) → Stop Φ w φ r₀ r₁ →
      let u := Φ.front (leg (sd Φ) φ 0 r₀)
      Over Φ y u (leg (sd Φ) φ r₀ r₁) → ∃ z, Ready Φ N₀ B₀ z ∧ z.μ = .idle ∧ z.x = x ∧ z.y = y ∧ z.u = u ∧ z.m = leg (sd Φ) φ r₀ r₁)
    {y : Env} (hy : y ∈ envS Φ G w φ) (hF : (see y, r.ini (see y)) ∈ F) :
    ∃ z, Ready Φ N₀ B₀ z ∧ z.μ = .idle ∧ z.env Φ = y ∧ z.m = r.ini (see y) ∧ Over Φ z.y y.2 z.m := by
  have ho := (H.rule.arcs y hy 0 _ .zero).1 hF
  have hb : ¬Boxed Φ.i Φ.a Φ.u := fun hb => by
    have h1 := ho.2.1.simple
    rw [ho.2.2.2, H.rule.box hb y] at h1
    exact const_not_simple _ h1
  obtain ⟨r₀, h0, hW, hf, hu⟩ := hy.2.2 hb
  obtain ⟨r₁, hs, e⟩ := H.rule.free hb y hy r₀ h0 hW hf
  have := I hb (resX y.1) (resY Φ.i y.1) (w y.1) (φ y.1) r₀ r₁ hy.1.1 hy.1.2.1 (res_dummy y.1) (H.bd hy.1) h0 hW hf hs
  simp only [hu] at this
  rw [e] at ho ⊢
  obtain ⟨z, h1, h2, h3, h4, h5, h6⟩ := this ho
  refine ⟨z, h1, h2, ?_, h6, ?_⟩
  · unfold Pt.env; rw [h3, h4, h5, view_good hy.1]
  · rw [h4, h6]; exact ho

end

end IGBlueprint.Lib.N11_4Sch
