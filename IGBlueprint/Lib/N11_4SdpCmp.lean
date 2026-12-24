import IGBlueprint.Lib.N11_4SdpMch
import IGBlueprint.Lib.N11_4RdpTop
import IGBlueprint.Lib.N11_4RmtChd

/-!
# Node 11.4, the departure of a walk at a boxed end: the comparison, chord by chord

`Boxd`: what the comparison gives for the chords at the box of a walk. `boxd_of`: it holds, from `CompareStep` and 11.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N11_4Sdp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Ext IGBlueprint.Lib.N11_4Rdp
open IGBlueprint.R11w

/-- The comparison at the box of a walk, chord by chord: `e` holds the records of the fronts of the alternative chords, `cl ε` is the depth
of agreement which gives closeness `ε`. -/
structure Boxd (J : Junction) (s : Side) (k : ℝ) (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ) (N : ℕ) (H M₀ c : ℝ) (ν : Kernel Key BoxRecord)
    (cl : ℝ → ℝ) : Prop where
  fin : IsFiniteMeasure ((J.box (.walk s)).F.base k)
  finν : IsFiniteKernel ν
  posM : 0 < M₀
  posc : 0 < c
  valid : N11_4R.boxValid (J.box (.walk s)).F N H
  near : ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → Near (2 * M₀) (recLaw (J.box (.walk s)).F k (x.zoomed J (.walk s))) (ν (x.key J))
  up : ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → (ν (x.key J)).map Prod.fst ≤ ENNReal.ofReal (Real.exp M₀) • (J.box (.walk s)).F.base k
  low : ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → LongSide J s x → ENNReal.ofReal c • (J.box (.walk s)).F.base k ≤ (ν (x.key J)).map Prod.fst
  adm : ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → ∀ᵐ u ∂ν (x.key J), u.2.2 = default
  close : ∀ ε : ℝ, 0 < ε → ∀ x x' : DepChord, x.OK J (.walk s) r N₀ B₀ → x'.OK J (.walk s) r N₀ B₀ → x.key J = x'.key J →
    (x.zoomed J (.walk s)).agrees (x'.zoomed J (.walk s)) (J.e.near (-(cl ε))) →
      Near ε (recLaw (J.box (.walk s)).F k (x.zoomed J (.walk s))) (recLaw (J.box (.walk s)).F k (x'.zoomed J (.walk s)))

/-- The auxiliary part of the records of fronts is the default. -/
theorem rec_default {F : BoxData} {N : ℕ} {H k : ℝ} (hF : F.valid N H) (d : ChordData) : ∀ᵐ u ∂recLaw F k d, u.2.2 = default := by
  unfold recLaw
  refine (ae_map_iff (meas_rec0 hF).aemeasurable (measurableSet_eq_fun measurable_snd.snd measurable_const)).2 (Eventually.of_forall fun _ => rfl)

theorem agrees_sub {a b : ChordData} {Z Z' : Region} (hZ : Z' ⊆ Z) (h : a.agrees b Z) : a.agrees b Z' :=
  N11_1FinDefs.agrees_mono hZ h

theorem boxd_of (hC : CompareStep) {J : Junction} {s : Side} (hL : 64 ≤ J.L) (hs : Rom.Site J (.walk s)) {k : ℝ} (hk : ordinary k)
    {r : Side → ℝ} (hr : ∀ s, -2 < r s) (N₀ : ℕ) (B₀ : ℝ) :
    ∃ (N : ℕ) (H M₀ c : ℝ) (ν : Kernel Key BoxRecord) (cl : ℝ → ℝ), Boxd J s k r N₀ B₀ N H M₀ c ν cl := by
  obtain ⟨N, B, δ, H, c, hB, hδ, hH, hc, hv, alt, place, ma, hx⟩ := hC J s hL hs k hk r hr N₀ B₀
  have hvF := N11_3Rmu.valid_of_boxValid hv
  obtain ⟨_, M₀, _, hM₀, -, hd⟩ := N11_3Rmu.n11_3WU k δ B H hk hδ hB hH N r hr _ hv
    (Crl.launch_far hv (hs.ok.models.edgeInner _ s hs.allows))
  obtain ⟨hfin, hnear, hclose⟩ := departure_front (N11_3Rmu.departuresW_of_U hd)
  obtain ⟨e, he, heq⟩ := rec_kernel hk hvF
  choose! R hR hcl using hclose
  -- one chord
  have one : ∀ x : DepChord, x.OK J (.walk s) r N₀ B₀ → ∃ A : Comparison 1, departureW (J.box (.walk s)).F A r N B δ H ∧
      A.before.d = x.zoomed J (.walk s) ∧ A.alt.d = alt (x.key J) ∧ A.alt.d.launch = (J.box (.walk s)).F.point ∧ A.alt.d.good ∧
      (∀ i, EqOn (A.before.place i) (place (x.key J) i) withRails) ∧
      (LongSide J s x → ENNReal.ofReal c • (J.box (.walk s)).F.base k ≤
        (frontLaw (J.box (.walk s)).F k A.alt.d).map (J.box (.walk s)).F.box.crossing) ∧
      (e.comap alt ma) (x.key J) = recLaw (J.box (.walk s)).F k A.alt.d := fun x ok => by
    obtain ⟨A, a1, a2, a3, a4, a5, a6, a7⟩ := hx x ok
    exact ⟨A, a1, a2, a3, a4, a5, a6, a7, by rw [← heq _ a5, a3]; rfl⟩
  refine ⟨N, H, M₀, c, e.comap alt ma, fun ε => H + R ε + 1, hfin, inferInstance, hM₀, hc, hv, fun x ok => ?_, fun x ok => ?_, fun x ok hl => ?_,
    fun x ok => ?_, fun ε hε x x' ok ok' hkey hag => ?_⟩
  · obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := one x ok
    obtain ⟨n1, n2, -⟩ := hnear A a1 a4
    rw [a8, ← a2]
    exact Near.map ⟨n1, n2⟩ (meas_rec0 hvF)
  · obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := one x ok
    rw [a8, recLaw_fst hvF]
    exact (front_cross hvF hd a1 a4).1
  · obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := one x ok
    rw [a8, recLaw_fst hvF]
    exact a7 hl
  · obtain ⟨A, a1, a2, a3, a4, a5, a6, a7, a8⟩ := one x ok
    rw [a8]
    exact rec_default hvF _
  · obtain ⟨A, a1, a2, a3, a4, a5, a6, -, -⟩ := one x ok
    obtain ⟨A', a1', a2', a3', a4', a5', a6', -, -⟩ := one x' ok'
    have ealt : A.alt.d = A'.alt.d := by rw [a3, a3', hkey]
    rw [← a2, ← a2']
    refine Near.map (hcl ε hε A A' a1 a1' ealt ⟨fun i z hz => (a6 i hz).trans ((show place (x.key J) i z = place (x'.key J) i z by rw [hkey]).trans (a6' i hz).symm), fun t => ?_⟩) (meas_rec0 hvF)
    cases t
    · show A.before.d.agrees A'.before.d _
      rw [a2, a2']
      refine agrees_sub ?_ hag
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact N11_4Rmt.band_near J.e (a1.2.1 i) (by linarith) hi
    · show A.alt.d.agrees A'.alt.d _
      rw [← ealt]
      exact agrees_self a5 _

end IGBlueprint.Lib.N11_4Sdp
