import MoT.S13MF
import MoT.S13S1C

/-!
# 13.M, part G: the seam inside the pieces of a chain is the seam in the chain

`e` lists the pieces on the side `σ` of the chord of `p`; `q` is the chain of these pieces with a chord in each. `f`, `f'` list the two sides of these chords, `d`, `d'`
are the same lists seen in the beads of `p`, where the chords of `q` are parts of the curve `C i`. Then the banks of `f`, `f'` are matched if and only if those of
`d`, `d'` are (`inner_iff`): the charts of the pieces are injective, and two pieces have only their marks in common.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13M

open MoT.Anc MoT.Sk13 MoT.S13C0

/-- The bank `s` of the pieces of `d` runs along the curve `C i` in the bead `i`. -/
def Runs (C : ℕ → Curve) (d : CutData) (s : Side) : Prop :=
  ∀ m, (d.out m).isSome → ∀ x > 0, (d.piece m).F (realPt (s.sign * x)) = (C (d.idx m)).run ((d.piece m).u s x) ∧
    (d.piece m).u s x ∈ Icc (0 : ℝ) 1

variable {γ : ℝ} {p q : RawChain (Dec hWin 1)} {e d d' f f' : CutData} {σ s t : Side} {C : ℕ → Curve}

theorem Along.runs {s : Side} (h : Along q f s) : Runs (fun i => curveAt q i 0) f s := fun m hm x hx => by
  obtain ⟨l, h', c, e1, h1⟩ := h m hm
  simp only [curveAt_eq e1]; exact h1 x hx

/-- A point of the open bank of a piece of `q` along the chord: where it is. -/
theorem bank_point (hf : Lists γ q s f) (hGq : Chords q) {m : ℕ} (hm : (f.out m).isSome) {x : ℝ} (hx : 0 < x) :
    (f.piece m).F (realPt (s.opp.sign * x)) ≠ pt 0 ∧ (f.piece m).F (realPt (s.opp.sign * x)) ≠ pole ∧
      (f.piece m).F (realPt (s.opp.sign * x)) ∈ closure half := by
  obtain ⟨l, h, c, e1, hp, -⟩ := hf.entry hm
  obtain ⟨l', h', c', e1', h1⟩ := hf.along m hm
  rw [e1] at e1'
  obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa using e1'
  have hc := hGq _ _ _ _ e1
  have h2 := time_mem hp s.opp hx
  have h3 := piece_times hp s.opp
  have h4 : (f.piece m).u s.opp x ∈ Ioo (0 : ℝ) 1 := ⟨h3.1.trans_lt h2.1, h2.2.trans_le h3.2.2⟩
  rw [(h1 x hx).1]
  refine ⟨fun e0 => ?_, fun e0 => ?_, ?_⟩
  · exact h4.1.ne' (hc.1 (Ioo_subset_Icc_self h4) ⟨le_rfl, zero_le_one⟩ (e0.trans (show (c 0).run 0 = pt 0 from hc.2.1).symm))
  · exact h4.2.ne (hc.1 (Ioo_subset_Icc_self h4) ⟨zero_le_one, le_rfl⟩ (e0.trans (show (c 0).run 1 = pole from hc.2.2.1).symm))
  · exact hc.2.2.2 (N9_8.run_mem_trace (c 0) _)

theorem Seam.of_same (h1 : f.out = d.out) (h2 : f'.out = d'.out) (h : Same (At γ f s) (At γ f' t) ↔ Same (At γ d s) (At γ d' t)) :
    Seam γ f s f' t ↔ Seam γ d s d' t := by
  unfold Seam
  rw [matched_iff, matched_iff, h, h1, h2]

/-- **The seam inside the pieces is the seam in the chain.** -/
theorem inner_iff (hG : Chords p) (he : Lists γ p σ e) (hq : forget q = e.out) (hGq : Chords q) (hC : ∀ i, (p i).isSome → (C i).Simple)
    (hf : Lists γ q s f) (hf' : Lists γ q s.opp f') (hN : Nest e d f) (hN' : Nest e d' f') (hd : Runs C d s.opp) (hd' : Runs C d' s) :
    Seam γ f s.opp f' s ↔ Seam γ d s.opp d' s := by
  refine Seam.of_same hN.out hN'.out ?_
  have key : ∀ m m' x x', (d.out m).isSome → (d'.out m').isSome → 0 < x → 0 < x' →
      ((f.idx m = f'.idx m' ∧ (f.piece m).u s.opp x = (f'.piece m').u s x') ↔
        (d.idx m = d'.idx m' ∧ (d.piece m).u s.opp x = (d'.piece m').u s x')) := by
    intro m m' x x' hm hm' hx hx'
    have hfm : (f.out m).isSome := by rwa [hN.out]
    have hfm' : (f'.out m').isSome := by rwa [hN'.out]
    have hn : (e.out (f.idx m)).isSome := hq ▸ hf.isSome hfm
    have hn' : (e.out (f'.idx m')).isSome := hq ▸ hf'.isSome hfm'
    have r1 := hf.along.runs m hfm x hx
    have r2 := hf'.along.runs m' hfm' x' (by simpa using hx')
    rw [opp_opp] at r2
    have b1 := bank_point hf hGq hfm hx
    have b2 := bank_point hf' hGq hfm' hx'
    rw [opp_opp] at b2
    have g1 := hd m hm x hx
    have g2 := hd' m' hm' x' hx'
    rw [hN.chart m hm (real_mem _), ← hN.idx m hm, Function.comp_apply] at g1
    rw [hN'.chart m' hm' (real_mem _), ← hN'.idx m' hm', Function.comp_apply] at g2
    rw [← hN.idx m hm, ← hN'.idx m' hm']
    obtain ⟨l, h, c, e1, hp, -⟩ := he.entry hn
    obtain ⟨l', h', c', e1', hp', -⟩ := he.entry hn'
    have hc := hG _ _ _ _ e1
    constructor
    · rintro ⟨h1, h2⟩
      have hz : (f.piece m).F (realPt (s.opp.sign * x)) = (f'.piece m').F (realPt (s.sign * x')) := by
        rw [r1.1, r2.1, h1, h2]
      refine ⟨by rw [h1], (hC _ (by rw [e1]; rfl)) g1.2 g2.2 ?_⟩
      rw [← g1.1, hz, h1]; exact g2.1
    · rintro ⟨h1, h2⟩
      have hP : (e.piece (f.idx m)).F ((f.piece m).F (realPt (s.opp.sign * x))) =
          (e.piece (f'.idx m')).F ((f'.piece m').F (realPt (s.sign * x'))) := by rw [g1.1, g2.1, h1, h2]
      rw [← h1, e1] at e1'
      obtain ⟨rfl, rfl, rfl⟩ : l = l' ∧ h = h' ∧ c = c' := by simpa using e1'
      have hst := S13S1.Host.strip hc hp
      have hnn : f.idx m = f'.idx m' := by
        by_contra hne
        have hU : (e.piece (f.idx m)).U ≠ (e.piece (f'.idx m')).U := fun h => hne (he.2.1 _ _ hn hn' h1 h)
        have m1 : (e.piece (f.idx m)).F ((f.piece m).F (realPt (s.opp.sign * x))) ∈ closure (e.piece (f.idx m)).U := by
          rw [← S13S1.closed_image hst]; exact mem_image_of_mem _ b1.2.2
        have m2 : (e.piece (f.idx m)).F ((f.piece m).F (realPt (s.opp.sign * x))) ∈ closure (e.piece (f'.idx m')).U := by
          rw [hP, ← S13S1.closed_image (S13S1.Host.strip hc hp')]; exact mem_image_of_mem _ b2.2.2
        rcases piece_pinch hc hp hp' hU m1 m2 with h3 | h3
        · exact b1.1 (hst.2 b1.2.2 (by have := real_mem 0; rwa [show realPt 0 = pt 0 from by simp [realPt]] at this) h3)
        · exact b1.2.1 (hst.2 b1.2.2 N4_5.pole_mem_closure_half h3)
      refine ⟨hnn, ?_⟩
      rw [← hnn] at hP r2
      have hz := hst.2 b1.2.2 b2.2.2 hP
      rw [r1.1, r2.1] at hz
      obtain ⟨⟨l₂, h₂, c₂⟩, e₂⟩ := Option.isSome_iff_exists.1 ((forget_isSome q _) ▸ hf.isSome hfm)
      simp only [curveAt_eq e₂] at hz
      exact (hGq _ _ _ _ e₂).1 r1.2 r2.2 hz
  constructor
  · rintro h _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', x', hm', hx', rfl, rfl, rfl⟩
    rw [← key m m' x x' hm hm' hx hx', ← hN.out, ← hN'.out]
    exact h _ _ _ _ _ _ ⟨m, x, by rwa [hN.out], hx, rfl, rfl, rfl⟩ ⟨m', x', by rwa [hN'.out], hx', rfl, rfl, rfl⟩
  · rintro h _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', x', hm', hx', rfl, rfl, rfl⟩
    rw [hN.out] at hm ⊢
    rw [hN'.out] at hm' ⊢
    rw [key m m' x x' hm hm' hx hx']
    exact h _ _ _ _ _ _ ⟨m, x, hm, hx, rfl, rfl, rfl⟩ ⟨m', x', hm', hx', rfl, rfl, rfl⟩

end MoT.S13M
