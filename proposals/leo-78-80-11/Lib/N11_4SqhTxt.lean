import IGBlueprint.Lib.N11_4SqcTxt
import IGBlueprint.Lib.N11_4SqaWrd

/-! # Node 11.4, the middle of a walk: the texts of `LocStepR` and `SealStep` with a clause on idle marks

`SameRim` says nothing at a mark of the word. A mark without weight (idle) of the old word need not be a mark of the new one (`Canon` even drops it). If the rest
of the stroke touches the line just there, then this point is seen through a cusp and none of its neighbours is, so nothing in the old `Twn` compares the readings.
`Firm d σ`: where the path `σ` touches the line at a mark, off the launch point, the reading jumps. `firm_of_tight`: this holds if the word has no idle marks. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw
open IGBlueprint.Lib.N11_4Sqc (Whole)

/-- At a mark which the path `σ` touches after its start the reading jumps. -/
def Firm (d : ChordData) (σ : Curve) : Prop := ∀ s : Side, ∀ u ∈ s.ray, u ∈ d.w.marks → d.f (realPt u) ∈ σ.trace → d.f (realPt u) ≠ d.launch →
  ¬ ∀ᶠ r in 𝓝 |u|, d.w.cum s r = d.w.cum s |u|

/-- `LocStepR` for paths which touch no idle mark. -/
def LocStepF : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E E' : Comparison 1), ordinary k → 0 < δ →
  Comparison.validW E N B δ → Comparison.validW E' N B δ → Shut far δ g E → Shut far δ g E' → SameRails E E' →
  ∀ σ σ', Run E.before.d σ → Run E'.before.d σ' → Disjoint σ.trace (g '' long) → Disjoint σ'.trace (g '' long) → Firm E.before.d σ → Firm E'.before.d σ' →
    ∀ c, c ∈ E.alt.d.region → c ∈ E'.alt.d.region → ∀ r : ℝ, 0 < r → Whole g c r →
      Twn k c r E.before.d σ E'.before.d σ' → Twn k c r E.alt.d σ E'.alt.d σ'

/-- `SealStep` for paths which touch no idle mark. -/
def SealStepF : Prop := ∀ (k : ℝ) (N : ℕ) (B δ : ℝ) (far : Bool) (g : ℂ → Sph) (E : Comparison 1) (d' : ChordData), ordinary k → 0 < δ →
  Comparison.validW E N B δ → d'.good → Shut far δ g E → Disjoint d'.region (g '' long) →
  ∀ σ σ', Run E.before.d σ → Run d' σ' → Disjoint σ.trace (g '' long) → Firm E.before.d σ → ∀ c, c ∈ E.alt.d.region → ∀ r : ℝ, 0 < r →
    (Twn k c r E.before.d σ d' σ' → Twn k c r E.alt.d σ d' σ') ∧ (Twn k c r d' σ' E.before.d σ → Twn k c r d' σ' E.alt.d σ)

/-- A word without idle marks has a jump at each mark. -/
theorem firm_of_tight {d : ChordData} (hw : d.w.ordered) (h : Tight d.w) (σ : Curve) : Firm d σ := by
  intro s u hu hm _ _ hn
  have hu' : 0 < s.sign * u := hu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu'
  have O := (N11_4Sqa.ordered_iff d.w).1 hw
  -- the mark on the side `s`
  obtain ⟨a, ha, rfl⟩ : ∃ a ∈ d.w.atSide s, a.1 = u := by
    rcases N11_4Sqa.mem_marks'.1 hm with h0 | ⟨t, a, ha, e⟩
    · exact absurd h0 hu0
    · have h1 := (O t).2 a ha
      rw [e] at h1
      have : t = s := by
        cases s <;> cases t <;> simp only [Side.sign] at h1 hu' <;> first | rfl | (exfalso; linarith)
      exact ⟨a, this ▸ ha, e⟩
  have ab : |a.1| = s.sign * a.1 := N11_4Sqa.abs_sg hu'.le
  have hfin : ∀ᶠ r in 𝓝[<] |a.1|, ∀ b ∈ d.w.atSide s, |b.1| < |a.1| → |b.1| < r := by
    have : ∀ l : Marks, ∀ᶠ r in 𝓝[<] |a.1|, ∀ b ∈ l, |b.1| < |a.1| → |b.1| < r := by
      intro l
      induction l with
      | nil => exact Eventually.of_forall fun r b hb => absurd hb (by simp)
      | cons b l ih =>
        have h1 : ∀ᶠ r in 𝓝[<] |a.1|, |b.1| < |a.1| → |b.1| < r := by
          by_cases k : |b.1| < |a.1|
          · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds k)] with r hr _ using hr
          · exact Eventually.of_forall fun r k' => absurd k' k
        filter_upwards [ih, h1] with r h2 h3 b' hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact h3
        · exact h2 b' hb'
    exact this _
  obtain ⟨r, ⟨h1, h2⟩, h3 : r < |a.1|⟩ := (((hn.filter_mono nhdsWithin_le_nhds).and hfin).and self_mem_nhdsWithin).exists
  obtain ⟨T1, T2⟩ := h s
  -- the two sums differ by the weight of `a`
  have key : ∀ l : Marks, l.Pairwise (fun a b => |a.1| < |b.1|) → a ∈ l → (∀ b ∈ l, |b.1| < |a.1| → |b.1| < r) →
      (l.map fun m => if |m.1| ≤ |a.1| then m.2 else 0).sum = (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum + a.2 := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd h (by simp)
    | cons b l ih =>
      intro hp hm hr
      rw [List.pairwise_cons] at hp
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · have z : ∀ q : ℝ, q ≤ |a.1| → (l.map fun m => if |m.1| ≤ q then m.2 else 0).sum = 0 := fun q hq => by
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
          exact ite_eq_right (not_le.2 (hq.trans_lt (hp.1 m hm)))
        rw [z _ le_rfl, z r h3.le, ite_eq_left le_rfl, ite_eq_right (not_le.2 h3)]; ring
      · have h4 := hp.1 a hm
        rw [ih hp.2 hm fun c hc => hr c (List.mem_cons_of_mem _ hc), ite_eq_left h4.le, ite_eq_left (hr b List.mem_cons_self h4).le]; ring
  have cs : ∀ q, d.w.cum s q = ((d.w.atSide s).map fun m => if |m.1| ≤ q then m.2 else 0).sum := fun q => by
    rw [N7_3Fin.cum_eq hw]
    congr 1
    refine List.map_congr_left fun m hm => ?_
    rw [N11_4Sqa.abs_sg ((O s).2 m hm)]
  have h5 := key _ T1 ha h2
  rw [← cs, ← cs, h1] at h5
  exact T2 a ha (by linarith)

theorem LocStepF.of_locR (h : N11_4Sqc.LocStepR) : LocStepF := fun k N B δ far g E E' hk hδ v v' s s' hr σ σ' hσ hσ' d d' _ _ =>
  h k N B δ far g E E' hk hδ v v' s s' hr σ σ' hσ hσ' d d'

theorem SealStepF.of_seal (h : SealStep) : SealStepF := fun k N B δ far g E d' hk hδ v hd' s h1 σ σ' hσ hσ' d _ =>
  h k N B δ far g E d' hk hδ v hd' s h1 σ σ' hσ hσ' d

end IGBlueprint.Lib.N11_4Sqh
