import IGBlueprint.Lib.N11_4RtmWrd
import IGBlueprint.Lib.N12_2FinRec
import IGBlueprint.Lib.S2_N11_4StrokeStop

/-! # Node 11.4: the middle comparison at one shape

`MiddleAt κ` is `MiddleStmt` at the shape `κ`, for chords whose flanks are simple half chords. `middleAt_of_trim`: it follows from `MiddleTrimAtS κ`,
because the trimmed record is a Borel function of the record (`meas_tr`; this is also the named statement `MidTrimMeasurable` of `N11_4TrimRoot`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Jns
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2

/-! ### Moving cuts -/

theorem mem_ext {e : End} {d : ℝ} {z : Sph} : z ∈ extendedLevel e d ↔ dilation (Real.exp (-(e.sign * d))) z ∈ atLevel 0 := by
  show ¬ high (e.sign * d) z ∧ ¬ low (e.sign * d) z ↔ ¬ high 0 (N10_9Fin.dl (e.sign * d) z) ∧ ¬ low 0 (N10_9Fin.dl (e.sign * d) z)
  rw [N10_9Fin.high_dl, N10_9Fin.low_dl, add_zero]

/-- A cut is a closed set `V`, moved to the height `D + a`. -/
def Moving (g : ℝ → Region) : Prop :=
  ∃ (e : End) (a : ℝ) (V : Set Sph), IsClosed V ∧ ∀ D, g D = dilation (Real.exp (-(e.sign * (D + a)))) ⁻¹' V

theorem moving_gate {X : ArcLabel} (hX : X.B.valid) (e : End) (a : ℝ) : Moving fun D => X.gate e (D + a) :=
  ⟨e, a, _, N11_3Fin.v_closed hX, fun _ => Set.ext fun _ => N12_2Fin.mem_gate⟩

theorem moving_level (e : End) (a : ℝ) : Moving fun D => extendedLevel e (D + a) :=
  ⟨e, a, _, N14_1.isClosed_atLevel 0, fun _ => Set.ext fun _ => mem_ext⟩

theorem Moving.closed {g : ℝ → Region} (h : Moving g) (D : ℝ) : IsClosed (g D) := by
  obtain ⟨e, a, V, hV, eg⟩ := h
  rw [eg]
  exact hV.preimage (N61_1.continuous_dilation (Real.exp_pos _).ne')

theorem meas_through_level (e : End) {V : Set Sph} (hV : IsClosed V) :
    Measurable fun q : ℝ × Curve => q.2.through (dilation (Real.exp (-(e.sign * q.1))) ⁻¹' V) :=
  CurveMeas.measurable_part.comp (measurable_snd.prodMk (measurable_const.prodMk (measurable_firstTime_level e hV)))

section
variable {Ω : Type} [MeasurableSpace Ω]

theorem meas_through {g : ℝ → Region} (h : Moving g) {D : Ω → ℝ} {c : Ω → Curve} (hD : Measurable D) (hc : Measurable c) :
    Measurable fun ω => (c ω).through (g (D ω)) := by
  obtain ⟨e, a, V, hV, eg⟩ := h
  have h2 : (fun ω => (c ω).through (g (D ω))) =
      (fun q : ℝ × Curve => q.2.through (dilation (Real.exp (-(e.sign * q.1))) ⁻¹' V)) ∘ fun ω => (D ω + a, c ω) :=
    funext fun ω => by simp only [Function.comp, eg]
  rw [h2]
  exact (meas_through_level e hV).comp ((hD.add_const a).prodMk hc)

theorem meas_cutTo {g : ℝ → Region} (h : Moving g) (e : End) {D : Ω → ℝ} {c : Ω → Curve} (hD : Measurable D) (hc : Measurable c) :
    Measurable fun ω => (c ω).cutTo e (g (D ω)) := by
  have hr : Measurable fun ω => (e.outward (c ω)).rev := N12_1Fin.measurable_rev.comp ((N12_2Fin.meas_outward e).comp hc)
  refine N12_1Fin.measurable_rev.comp ?_
  have e1 : (fun ω => (e.outward (c ω)).rev.after ((e.outward (c ω)).rev.through (g (D ω)))) =
      fun ω => N10_9Fin.aft ((e.outward (c ω)).rev, (e.outward (c ω)).rev.through (g (D ω))) :=
    funext fun ω => N10_9Fin.after_eq (N11_3Fin.through_pre _ _)
  show Measurable fun ω => (e.outward (c ω)).rev.after ((e.outward (c ω)).rev.through (g (D ω)))
  rw [e1]
  exact N10_9Fin.measurable_aft.comp (hr.prodMk (meas_through h hD hr))

theorem meas_betweenCuts {g : End → ℝ → Region} (h : ∀ e, Moving (g e)) {D : End → Ω → ℝ} {c : Ω → Curve} (hD : ∀ e, Measurable (D e))
    (hc : Measurable c) : Measurable fun ω => (c ω).betweenCuts fun e => g e (D e ω) :=
  N47_2FinLaw.meas_between hc (N1_1.measurable_finish.comp (meas_cutTo (h _) _ (hD _) hc))
    (N1_1.measurable_finish.comp (meas_cutTo (h _) _ (hD _) hc))
end

theorem moving_cutOf {J : Junction} (hJ : J.OK) {κ : Shape} (hκ : J.allows κ) (t : Side) : Moving fun D => cutOf J κ t D := by
  unfold cutOf
  cases h : J.flank κ t with
  | none => exact moving_level _ _
  | some P =>
    refine moving_gate ?_ _ _
    cases κ with
    | free => simp [Junction.flank] at h
    | redraw =>
      simp only [Junction.flank] at h
      split_ifs at h with h1
      obtain rfl := Option.some.inj h
      exact (hJ.valid.2.1 J.h t h1).1
    | walk s =>
      simp only [Junction.flank] at h
      split_ifs at h with h1
      obtain rfl := Option.some.inj h
      exact (hJ.valid.1 J.i).1

/-! ### The trimmed record as a function of the record -/

/-- The trimmed record, read from the record. -/
def tr (J₀ J₁ : Junction) (κ : Shape) (z : (ℝ × ℝ) × Key) : (ℝ × ℝ) × Key :=
  (z.1, (fun t => (z.2.1 t).betweenCuts fun e => if e = J₀.e then cutOf J₀ κ t z.1.1 else cutOf J₁ κ t z.1.2), z.2.2)

theorem trim_tr (J₀ J₁ : Junction) (κ : Shape) (x : MidChord) : trim J₀ J₁ κ x = tr J₀ J₁ κ (x.record J₀ κ) := rfl

theorem meas_tr {J₀ J₁ : Junction} (hJ₀ : J₀.OK) (hJ₁ : J₁.OK) {κ : Shape} (h₀ : J₀.allows κ) (h₁ : J₁.allows κ) :
    Measurable (tr J₀ J₁ κ) := by
  refine measurable_fst.prodMk (Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) (measurable_snd.comp measurable_snd))
  have hc : Measurable fun z : (ℝ × ℝ) × Key => z.2.1 t := (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h := meas_betweenCuts (Ω := (ℝ × ℝ) × Key) (g := fun e D => if e = J₀.e then cutOf J₀ κ t D else cutOf J₁ κ t D)
    (D := fun e z => if e = J₀.e then z.1.1 else z.1.2) (c := fun z => z.2.1 t) (fun e => ?_) (fun e => ?_) hc
  · convert h using 4 with z e
    split_ifs <;> rfl
  · by_cases he : e = J₀.e
    · simp only [ite_eq_left he]; exact moving_cutOf hJ₀ h₀ t
    · simp only [ite_eq_right he]; exact moving_cutOf hJ₁ h₁ t
  · by_cases he : e = J₀.e
    · simp only [ite_eq_left he]; exact measurable_fst.comp measurable_fst
    · simp only [ite_eq_right he]; exact measurable_snd.comp measurable_fst

/-! ### The middle comparison at one shape -/

/-- The middle comparison between two junctions, for chords whose flanks are simple half chords. -/
def MiddleOn (J₀ J₁ : Junction) (κ : Shape) : Prop :=
    ∀ (r₀ r₁ : Side → ℝ), (∀ s, -2 < r₀ s) → (∀ s, -2 < r₁ s) → ∀ (ρ : Side → Sph → ℝ),
      (∀ s, Measurable (ρ s)) → ∀ (N₀ : ℕ) (B₀ : ℝ),
      ∃ (N : ℕ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧
        ∃ (C : MidChord → Comparison 3) (alt : (ℝ × ℝ) × Key → ChordData)
          (place : (ℝ × ℝ) × Key × Key → Fin 3 → ℂ → Sph), Measurable alt ∧
          (∀ k, ordinary k → ∃ (R : Kernel ((ℝ × ℝ) × Key) Curve)
              (rd phys : ((ℝ × ℝ) × Key) × Curve → Curve) (Kp : Set (((ℝ × ℝ) × Key) × Curve)),
            IsFiniteKernel R ∧ Measurable rd ∧ Measurable phys ∧ MeasurableSet Kp ∧
            ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
              let z := x.record J₀ κ
              (C x).law k true = R z ∧
              (C x).law k false =
                ((x.d.law k).restrict {m | (z, m) ∈ Kp}).map (fun m => rd (z, m)) ∧
              (∀ m, x.Arc J₀ J₁ κ m → (z, m) ∈ Kp ∧ phys (z, rd (z, m)) = m) ∧
              (∀ m, (z, m) ∈ Kp → (phys (z, rd (z, m))).Prefix m) ∧
              (∀ᵐ m ∂(x.d.law k), (z, m) ∈ Kp → x.Arc J₀ J₁ κ (phys (z, rd (z, m)))) ∧
              ∀ m c, x.Arc J₀ J₁ κ m → m.Prefix c → (z, c) ∈ Kp ∧ rd (z, c) = rd (z, m)) ∧
          (∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
            Comparison.validW (C x) N B δ ∧ (C x).before.d = x.d ∧
            (C x).alt.d = alt (x.record J₀ κ) ∧
            (∀ i, EqOn ((C x).before.place i) (place (x.key J₀ J₁ κ) i) withRails) ∧
            ∀ m, x.Arc J₀ J₁ κ m → ∀ t,
              let P := (C x).A t
              let c := m.map (InverseOn P.d.f (closure half))
              P.confined (C x).S c ∧ P.read (C x).S c ∈ (C x).keep ∧
                P.physical (P.read (C x).S c) = m) ∧
          ∀ x y : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → y.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → HalfFlanks y →
            x.key J₀ J₁ κ = y.key J₀ J₁ κ → ∀ Z : Region, IsOpen Z → x.d.agrees y.d Z →
              (C x).alt.d.agrees (C y).alt.d Z

/-- **`MiddleStmt` at the shape `κ`, for chords whose flanks are simple half chords.** -/
def MiddleAt (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → J₀.allows κ → J₁.allows κ → MiddleOn J₀ J₁ κ

/-- Each shield label of the junction on an active side is used by some chord. -/
def EdgesUsed (J : Junction) : Prop := ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c

/-- `MiddleAt κ` for junctions whose shield labels are used; the join of 11.4 has only these. -/
def MiddleAtU (κ : Shape) : Prop :=
  ∀ (J₀ J₁ : Junction), MidChord.Ends J₀ J₁ → EdgesUsed J₀ → EdgesUsed J₁ → J₀.allows κ → J₁.allows κ → MiddleOn J₀ J₁ κ

theorem MiddleAt.used {κ : Shape} (h : MiddleAt κ) : MiddleAtU κ := fun J₀ J₁ E _ _ => h J₀ J₁ E

/-- `MiddleStmt` says more. -/
theorem middleAt_of_stmt (h : MiddleStmt) (κ : Shape) : MiddleAt κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, hB, hδ, C, alt, place, h1, h2, h3, h4⟩ := h J₀ J₁ E κ a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  refine ⟨N, B, δ, hB, hδ, C, alt, place, h1, fun k hk => ?_, fun x hx _ => h3 x hx, fun x y hx hy _ _ e Z _ => h4 x y hx hy e Z⟩
  obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h2 k hk
  exact ⟨R, rd, phys, Kp, f1, f2, f3, f4, fun x hx _ => f5 x hx⟩

/-- **The comparison with a trimmed reference gives the one with the whole record.** -/
theorem middleAt_of_trim {κ : Shape} (h : MiddleTrimAtS κ) : MiddleAt κ := by
  intro J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  obtain ⟨N, B, δ, H, hB, hδ, C, alt, place, φ, pic, h1, -, -, -, h5, h6, h7⟩ := h J₀ J₁ E a₀ a₁ r₀ r₁ g₀ g₁ ρ mρ N₀ B₀
  have mτ := meas_tr E.ok₀ E.ok₁ a₀ a₁
  have mτ' : Measurable fun q : ((ℝ × ℝ) × Key) × Curve => (tr J₀ J₁ κ q.1, q.2) := (mτ.comp measurable_fst).prodMk measurable_snd
  refine ⟨N, B, δ, hB, hδ, C, fun z => alt (tr J₀ J₁ κ z), place, h1.comp mτ, fun k hk => ?_, fun x hx hs => ?_,
    fun x y hx hy hsx hsy e => (h7 x y hx hy hsx hsy e).1⟩
  · obtain ⟨R, rd, phys, Kp, f1, f2, f3, f4, f5⟩ := h5 k hk
    refine ⟨R.comap _ mτ, fun q => rd (tr J₀ J₁ κ q.1, q.2), fun q => phys (tr J₀ J₁ κ q.1, q.2),
      (fun q => (tr J₀ J₁ κ q.1, q.2)) ⁻¹' Kp, inferInstance, f2.comp mτ', f3.comp mτ', f4.preimage mτ', fun x hx hs => ?_⟩
    obtain ⟨b1, b2, b3, -, b4, b5, b6⟩ := f5 x hx hs
    exact ⟨b1, b2, b3, b4, b5, b6⟩
  · obtain ⟨b1, b2, b3, b4, -, -, -, b5⟩ := h6 x hx hs
    exact ⟨b1, b2, b3, b4, b5⟩

end IGBlueprint.Lib.N11_4Jns
