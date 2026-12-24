import IGBlueprint.Lib.N11_4ShbSum
import IGBlueprint.Lib.N11_4SdjWal
import IGBlueprint.Lib.N11_4SdjRoot
import IGBlueprint.Lib.N11_4SdyFin

/-! # Node 11.4, the middle of a walk: `LawPart` from its parts

`cx_of`: for almost every first walk all what the parts give holds in the environment. `lawPart_of`: **`LawPartA i k p` from `Parts i k p`**. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shb
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch IGBlueprint.Lib.N11_4Rdd2
open IGBlueprint.Lib.N11_4Sdm (Pt Mode Env Ref see meas_see Rule Over Stroke strokeLaw ded wal wnd)
open IGBlueprint.Lib.N11_4Sdg (sd)
open IGBlueprint.Lib.N11_4Sdj (Geo Before)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open Strand (Based)

variable {A : Scheme}

/-- What the parts give for one strand. -/
structure PartsAt (Φ : Strand A) (n : ℕ) (B : ℝ) : Prop where
  env : ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Dep y c → Start Φ x y w φ (Φ.front c)
  dd : ∀ x y w φ, Spot Φ n B x y w φ → ∀ r : ℝ, 0 < r → (fp (sd Φ) φ r ∈ ded Φ y ↔ w.val r ≤ 0)
  follow : ∀ x y w φ, Spot Φ n B x y w φ → Follows Φ x y w φ
  fresh : ∀ x y w φ, Spot Φ n B x y w φ → MarkAt Φ x y w φ .fresh
  launch : ∀ x y w φ, Spot Φ n B x y w φ → MarkAt Φ x y w φ .launch
  fine : ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, ∀ m z σ, Live Φ w φ x y (Φ.front c) m z → Cut Φ x y (Φ.front c) m σ →
    (way (Φ.front c) (m.join σ)).Prefix c → Stroke Φ z σ
  prog : ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Mid y c → ∀ m z, Live Φ w φ x y (Φ.front c) m z → m.Prefix (Φ.arc c) →
    ∃ σ, Cut Φ x y (Φ.front c) m σ ∧ (m.join σ).Prefix (Φ.arc c)
  keep : ∀ x y w φ, Spot Φ n B x y w φ → ∀ᵐ c ∂wlk Φ w φ, Φ.Mid y c → ∀ m r₀ r₁, m.Prefix (Φ.arc c) → m.finish = fp (sd Φ) φ r₁ → 0 ≤ r₀ → Stop Φ w φ r₀ r₁ →
    fp (sd Φ) φ r₁ ∉ Φ.V Φ.b → (¬Boxed Φ.i Φ.a Φ.u ∧ fp (sd Φ) φ r₀ ∈ Φ.W Φ.a ∨ fp (sd Φ) φ r₀ ∈ ded Φ y ∧ fp (sd Φ) φ r₀ ∉ wnd Φ Φ.a ∪ wnd Φ Φ.b) →
    Far Φ y (Φ.front c) m

variable {Φ : Strand A} {Dm : ℝ} {n : ℕ} {B : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph} {r : Rule Ref}
  {F : Set (Ref × Curve)} {S : Env × Curve → Pt} {St : Kernel (Env × Curve) Curve}

/-- What the rule says in the environments with the view `v`. -/
theorem good_of (hF : RuleOK Φ G w φ r F) {v : View} {x y : Curve} (ex : resX v = x) (ey : resY Φ.i v = y) {u : Curve × Curve}
    (h : (v, u) ∈ envS Φ G w φ) (s : Start Φ x y (w v) (φ v) u) : Good Φ (w v) (φ v) r F v x y u := by
  subst ex ey
  exact ⟨s, fun hb => hF.free hb (v, u) h, hF.gate (v, u) h, hF.foot (v, u) h, hF.live (v, u) h, hF.arcs (v, u) h⟩

/-- **All what holds for almost every first walk.** -/
theorem cx_of (T : N11_4Sch.Site Φ Dm) (H : PartsAt Φ n B) (hf : Fam Φ n B G w φ f) (hF : RuleOK Φ G w φ r F)
    (sel : ∀ q ∈ liveS Φ G w φ, LiveAt Φ w φ q (S q)) (ker : ∀ z ∈ ptS Φ G w φ r, St z = strokeLaw Φ (S z))
    (aH : ∀ j, Ana {q : Env × Curve | q.1 ∈ envS Φ G w φ ∧ Hist Φ r q.1 j q.2}) (aP : Ana (ptS Φ G w φ r))
    (run : ∀ y ∈ envS Φ G w φ, ∀ j, ∀ᵐ m ∂(r.pull see meas_see).run St j y, Hist Φ r y j m ∧ ((see y, m) ∈ r.Lv → (y, m) ∈ ptS Φ G w φ r))
    {x : Curve} (hx : x ∈ Φ.mids false) : ∀ᵐ y ∂Φ.pre x, Cx Φ Dm G w φ r F S St (Φ.view x y) x y n B ∧ Env1 Φ x y (w (Φ.view x y)) (φ (Φ.view x y)) ∧
      Φ.run x y = wlk Φ (w (Φ.view x y)) (φ (Φ.view x y)) := by
  have G' := T.geo
  have L0 : 0 < Φ.L := G'.pos
  have hd : ∀ e, Φ.p.clearEnds (Φ.h e - 40 * Φ.L) := fun e => N11_4Sdj.clear_mono T.ok.clear (sub_le_sub_right
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) L0.le)).trans (le_max_left _ _)) _)
  filter_upwards [hf.law x hx, N11_4Sdp.pre_good G' x, N11_4Sdj.ae_walk N11_4Sdj.wallStep T.hk T.hp T.one G' hd hx.1] with y ⟨hG, hr⟩ ⟨hy, dy⟩ ⟨_, hs⟩
  set v := Φ.view x y with hv'
  have hv : v ∈ goodV Φ G := N11_4Sdp.mem_goodV G' T.big hx hy dy hG
  obtain ⟨ex, ey⟩ := N11_4Sdp.res_view G' T.big hx hy dy
  have hr' : Φ.run x y = wlk Φ (w v) (φ v) := hr
  have hb := (hf.bed v hv).1
  rw [ex, ey] at hb
  have sp : Spot Φ n B x y (w v) (φ v) := ⟨hx, hy, dy, hb⟩
  have fo := H.follow _ _ _ _ sp
  have O : One Φ (w v) (φ v) r F v x y n B := ⟨G', ex, ey, sp, hF.disj, fun hb y => hF.box hb y⟩
  rw [hr'] at hs
  have envA : ∀ {u : Curve × Curve}, Start Φ x y (w v) (φ v) u → (v, u) ∈ envS Φ G w φ := fun {u} s => by
    refine ⟨hv, fun hb => ⟨hv, ?_⟩, s.free⟩
    obtain ⟨z, hz⟩ := s.box hb
    refine ⟨z, ?_⟩
    show Live Φ (w v) (φ v) (resX v) (resY Φ.i v) u _ z
    rw [ex, ey]; exact hz
  have env := (H.env _ _ _ _ sp).mono fun c h hd => envA (h hd)
  have box : ∀ᵐ c ∂wlk Φ (w v) (φ v), Φ.Dep y c → Boxed Φ.i Φ.a Φ.u → Goes Φ c (Curve.const (Φ.front c).1.finish) := by
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · exact (fo.box hb).mono fun c h hd _ => h hd
    · exact Eventually.of_forall fun c _ h => absurd h hb
  have free : ∀ᵐ c ∂wlk Φ (w v) (φ v), Φ.Dep y c → ¬Boxed Φ.i Φ.a Φ.u → ∀ r₀ r₁, 0 ≤ r₀ → fp (sd Φ) (φ v) r₀ ∈ Φ.W Φ.a →
      (∀ q, 0 ≤ q → q < r₀ → fp (sd Φ) (φ v) q ∉ Φ.W Φ.a) → Stop Φ (w v) (φ v) r₀ r₁ → Goes Φ c (leg (sd Φ) (φ v) r₀ r₁) := by
    by_cases hb : Boxed Φ.i Φ.a Φ.u
    · exact Eventually.of_forall fun c _ h => absurd hb h
    · exact (fo.free hb).mono fun c h hd _ => h hd
  refine ⟨⟨T, O, aH, aP, sel, ker, run, env, ?_, H.fresh _ _ _ _ sp, H.launch _ _ _ _ sp, hr' ▸ N11_4Sdy.run_fin x y⟩,
    ⟨H.dd _ _ _ _ sp, fo.ord⟩, hr'⟩
  filter_upwards [H.env _ _ _ _ sp, hs, box, free, fo.aft, H.fine _ _ _ _ sp, H.prog _ _ _ _ sp, H.keep _ _ _ _ sp] with c h1 h2 h3 h4 h5 h6 h7 h8 hd
  exact ⟨⟨O, good_of hF ex ey (envA (h1 hd)) (h1 hd)⟩, N11_4Sdj.simple_chord h2.1, h3 hd, h4 hd, h5 _, h6, h7, h8⟩

/-- **`LawPartA` from its parts.** -/
theorem lawPart_of {i : Bool} {k : ℝ} {p : Profile} (P : Parts i k p) : LawPartA i k p := by
  intro n B hk hp h1
  filter_upwards [P.env n B hk hp h1, P.ded n B hk hp h1, P.follow n B hk hp h1, P.fresh n B hk hp h1, P.launch n B hk hp h1, P.fine n B hk hp h1,
    P.prog n B hk hp h1, P.keep n B hk hp h1] with L q1 q2 q3 q4 q5 q6 q7 q8
  intro A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D1, q1⟩ := q1 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D2, q2⟩ := q2 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D3, q3⟩ := q3 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D4, q4⟩ := q4 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D5, q5⟩ := q5 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D6, q6⟩ := q6 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D7, q7⟩ := q7 A hA J₀ J₁ hB₀ hB₁ s
  obtain ⟨-, D8, q8⟩ := q8 A hA J₀ J₁ hB₀ hB₁ s
  let Ds : Finset ℝ := {D1, D2, D3, D4, D5, D6, D7, D8}
  have hDs : Ds.Nonempty := ⟨D1, by simp [Ds]⟩
  refine ⟨(), Ds.max' hDs, fun C D D₀ D₁ => ?_⟩
  intro Φ T G w φ f hf r F hF S St fSt sel ker aH aP run
  have t : ∀ d ∈ Ds, N11_4Sch.Site Φ d := fun d hd => { T with ok := { T.ok with deep := (Ds.le_max' d hd).trans T.ok.deep } }
  have H : PartsAt Φ n B := ⟨q1 C D D₀ D₁ (t D1 (by simp [Ds])), q2 C D D₀ D₁ (t D2 (by simp [Ds])), q3 C D D₀ D₁ (t D3 (by simp [Ds])),
    q4 C D D₀ D₁ (t D4 (by simp [Ds])), q5 C D D₀ D₁ (t D5 (by simp [Ds])), q6 C D D₀ D₁ (t D6 (by simp [Ds])), q7 C D D₀ D₁ (t D7 (by simp [Ds])),
    q8 C D D₀ D₁ (t D8 (by simp [Ds]))⟩
  refine ⟨fun x hx => ?_, n + 1, fun x hx => ?_⟩
  · filter_upwards [cx_of T H hf hF sel ker aH aP run hx] with y ⟨X, _, hr⟩
    have e : Φ.law₀ x y = law0 Φ w φ (Φ.view x y) y := by unfold Strand.law₀ law0; rw [hr]
    rw [e]; exact X.env0
  · filter_upwards [cx_of T H hf hF sel ker aH aP run hx] with y ⟨X, K, hr⟩
    exact X.law K hF.mF hr _

end IGBlueprint.Lib.N11_4Shb
