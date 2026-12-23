import IGBlueprint.Lib.N48_4FinCel
import IGBlueprint.Lib.N48_4FinPos
import IGBlueprint.Lib.N48_4FinSrv
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 48.4: the strip path and its positions on the walls

`stp S`: the path `S` in the compactified logarithmic plane, from `1` to `-1`, on the clock `[0, 1]`. `Run.exists_pos`: along each wall the
path has a strictly decreasing position, which gives the contact at each time at which the path is at a contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N36_2Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl

/-- The strip path. -/
def stp (S : ℝ → ℂ) (u : ℝ) : ℂ := if u ≤ 0 then 1 else if u < 1 then pk (S (lt u)) else -1

theorem stp_zero (S : ℝ → ℂ) : stp S 0 = 1 := by simp [stp]

theorem stp_one (S : ℝ → ℂ) : stp S 1 = -1 := by simp [stp]

theorem stp_mid (S : ℝ → ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : stp S t = pk (S (lt t)) := by
  simp [stp, not_le.2 ht.1, ht.2]

theorem stp_sig (S : ℝ → ℂ) (x : ℝ) : stp S (Real.sigmoid x) = pk (S x) := by rw [stp_mid S (sig_mem x), lt_sig]

theorem stp_cont {S : ℝ → ℂ} (cS : Continuous S) (top : Tendsto (Complex.re ∘ S) atBot atTop) (bot : Tendsto (Complex.re ∘ S) atTop atBot) :
    ContinuousOn (stp S) (Icc 0 1) := by
  intro t ht
  rcases Icc_cases ht with rfl | rfl | h
  · have h1 : Tendsto (stp S) (𝓝[>] 0) (𝓝 1) := by
      refine (tendsto_pk_right (g := fun t => S (lt t)) (top.comp tendsto_lt_zero)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
      exact (stp_mid S ht).symm
    have h2 : ContinuousWithinAt (stp S) (insert 0 (Ioi 0)) 0 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, stp_zero]; exact h1)
    exact h2.mono fun x hx => hx.1.eq_or_lt.imp Eq.symm id
  · have h1 : Tendsto (stp S) (𝓝[<] 1) (𝓝 (-1)) := by
      refine (tendsto_pk_left (g := fun t => S (lt t)) (bot.comp tendsto_lt_one)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
      exact (stp_mid S ht).symm
    have h2 : ContinuousWithinAt (stp S) (insert 1 (Iio 1)) 1 :=
      continuousWithinAt_insert_self.2 (by rw [ContinuousWithinAt, stp_one]; exact h1)
    exact h2.mono fun x hx => hx.2.eq_or_lt.imp id id
  · have h1 : ContinuousAt (fun t => pk (S (lt t))) t :=
      (continuous_pk.comp cS).continuousAt.comp (f := lt) (continuousOn_lt.continuousAt (Ioo_mem_nhds h.1 h.2))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h.1 h.2] with s hs
    exact (stp_mid S hs).symm

/-- **The position of the path along one wall.** -/
structure Pst (T : Set Lens) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (f : ℝ → ℂ) (Z : Set ℝ) (u w : Lens → ℝ) (P : ℝ → ℝ) : Prop where
  anti : StrictAntiOn P (Icc 0 1)
  cont : ContinuousOn P (Icc 0 1)
  con : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ Z, stp S s = lineArc f y ↔ P s = y
  at0 : ∀ l ∈ T, P (Real.sigmoid (φ l 0)) = w l
  at1 : ∀ l ∈ T, P (Real.sigmoid (φ l 1)) = u l
  inn : ∀ l ∈ T, ∀ s ∈ Icc (0:ℝ) 1, P s ∈ Ioo (u l) (w l) → s ∈ Ioo (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l 1))

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {f : ℝ → ℂ} {Z : Set ℝ} {u w : Lens → ℝ} {l : Lens}

theorem i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The times of a lens. -/
theorem Base.tile (H : Base a c T B φ S) (hl : l ∈ T) {s : ℝ} (hs : s ∈ Ioo (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l 1))) :
    ∃ v ∈ Ioo (0:ℝ) 1, Real.sigmoid (φ l v) = s := by
  have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨(Real.sigmoid_pos _).trans hs.1, hs.2.trans (Real.sigmoid_lt_one _)⟩
  have h1 : φ l 0 < lt s := by rw [← sig_lt hs'] at hs; exact Real.sigmoid_lt_iff.1 hs.1
  have h2 : lt s < φ l 1 := by rw [← sig_lt hs'] at hs; exact Real.sigmoid_lt_iff.1 hs.2
  obtain ⟨v, hv, e⟩ := intermediate_value_Ioo zero_le_one (H.cont l hl) ⟨h1, h2⟩
  exact ⟨v, hv, by rw [e, sig_lt hs']⟩

theorem Base.sig_mono (H : Base a c T B φ S) (hl : l ∈ T) {v v' : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hv' : v' ∈ Icc (0:ℝ) 1) (h : v < v') :
    Real.sigmoid (φ l v) < Real.sigmoid (φ l v') := Real.sigmoid_lt (H.mono l hl hv hv' h)

theorem Base.tile_mem (H : Base a c T B φ S) (hl : l ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    Real.sigmoid (φ l v) ∈ Ioo (Real.sigmoid (φ l 0)) (Real.sigmoid (φ l 1)) :=
  ⟨H.sig_mono hl i0 (Ioo_subset_Icc_self hv) hv.1, H.sig_mono hl (Ioo_subset_Icc_self hv) i1 hv.2⟩

namespace Run

variable (H : Run a c T B φ S)
include H

/-- The strip path in a lens. -/
theorem stp_lens (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : pt (stp S (Real.sigmoid (φ l v))) = l.chart (exchange ((B l).run v)) := by
  rw [stp_sig, H.path l hl v hv]; exact H.toBase.lp_packed hl hv

theorem stp_exit (hl : l ∈ T) : pt (stp S (Real.sigmoid (φ l 0))) = l.exit := by
  rw [H.stp_lens hl i0, (H.ch l hl).st, N33_1Fin.exchange_zero]; rfl

theorem stp_entry (hl : l ∈ T) : pt (stp S (Real.sigmoid (φ l 1))) = l.entry := by
  rw [H.stp_lens hl i1, (H.ch l hl).fn, N33_1Fin.exchange_pole]; rfl

theorem stp_room (hl : l ∈ T) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) : pt (stp S (Real.sigmoid (φ l v))) ∈ closure l.room := by
  rw [H.stp_lens hl hv]; exact (H.inc l hl).1.2.2.2.1.mapsTo (H.toBase.mem_cl hl hv)

/-- Inside a lens the path is at no end of the lens. -/
theorem stp_ne (hl : l ∈ T) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    pt (stp S (Real.sigmoid (φ l v))) ≠ l.exit ∧ pt (stp S (Real.sigmoid (φ l v))) ≠ l.entry := by
  have hvI := Ioo_subset_Icc_self hv
  have hi := (H.inc l hl).1.2.2.2.1.injOn
  rw [H.stp_lens hl hvI]
  constructor
  · intro e
    have := hi (H.toBase.mem_cl hl hvI) pole_mem e
    refine (H.ch l hl).st' v ⟨hv.1, hv.2.le⟩ ?_
    rw [← N3_2.exchange_exchange ((B l).run v), this, N33_1Fin.exchange_pole]
  · intro e
    have := hi (H.toBase.mem_cl hl hvI) (real_mem 0) (e.trans (by simp [Lens.entry, realPt]))
    refine (H.ch l hl).fn' v ⟨hv.1.le, hv.2⟩ ?_
    rw [← N3_2.exchange_exchange ((B l).run v), this]
    simpa [realPt] using N33_1Fin.exchange_zero

theorem exists_pos (W : Wal a c T f Z u w) : ∃ P, Pst T φ S f Z u w P := by
  have hB := H.toBase
  have hinj : Injective pt := OnePoint.coe_injective
  have hT : Tiles (ι := T) (lineArc f) (stp S) Z (fun l => Real.sigmoid (φ l 0)) (fun l => Real.sigmoid (φ l 1)) (fun l => u l) (fun l => w l) := by
    refine ⟨⟨lineArc_continuousOn W.line, lineArc_injOn W.line, stp_cont H.cS H.top H.bot, W.Zs, fun l => Real.sigmoid_nonneg _,
      fun l => hB.sig_mono l.2 i0 i1 one_pos, fun l => Real.sigmoid_le_one _, fun l => W.wZ l l.2, fun l => W.uZ l l.2,
      fun l => hinj ((H.stp_exit l.2).trans (W.ex l l.2)), fun l => hinj ((H.stp_entry l.2).trans (W.en l l.2)), fun s hs => ?_,
      fun l s hs y hy e => ?_, fun l l' h => ?_⟩, fun l => W.uw l l.2, fun l => W.free l l.2, fun y hy hyZ => ?_, W.thin, fun l l' e e' => ?_,
      fun s t hs hst ht => ?_⟩
    · rcases Icc_cases hs with rfl | rfl | h
      · exact .inr ⟨1, W.one, by rw [stp_zero, lineArc_one]⟩
      · exact .inr ⟨0, W.zero, by rw [stp_one, lineArc_zero]⟩
      · rcases H.cov (lt s) with ⟨l, hl, v, hv, e⟩ | hz
        · exact .inl ⟨⟨l, hl⟩, by rw [← sig_lt h, ← e]; exact hB.tile_mem hl hv⟩
        · obtain ⟨y, hy, e⟩ := W.hit _ hz
          exact .inr ⟨y, hy, by rw [stp_mid S h, e]⟩
    · obtain ⟨v, hv, rfl⟩ := hB.tile l.2 hs
      have h1 := H.stp_room l.2 (Ioo_subset_Icc_self hv)
      obtain ⟨n1, n2⟩ := H.stp_ne l.2 hv
      rw [e] at h1 n1 n2
      rcases W.ends l l.2 y hy h1 with h | h
      · exact n2 (by rw [W.en l l.2, h])
      · exact n1 (by rw [W.ex l l.2, h])
    · obtain ⟨s, h1, h2⟩ := h
      obtain ⟨v, hv, e⟩ := hB.tile l.2 h1
      obtain ⟨v', hv', e'⟩ := hB.tile l'.2 h2
      have := H.disj l l.2 l' l'.2 ⟨φ l v, ⟨v, hv, rfl⟩, v', hv', Real.sigmoid_injective (e'.trans e.symm)⟩
      rw [this]; exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨l, hl, h⟩ := W.gap y hy hyZ
      exact ⟨⟨l, hl⟩, h⟩
    · have := W.uni l l.2 l' l'.2 e e'
      rw [this]; exact ⟨rfl, rfl⟩
    · obtain ⟨s', h1, h2⟩ := exists_between hst
      obtain ⟨t', h3, h4⟩ := exists_between h2
      have hs' : s' ∈ Ioo (0:ℝ) 1 := ⟨hs.trans_lt h1, h2.trans_le ht⟩
      have ht' : t' ∈ Ioo (0:ℝ) 1 := ⟨hs'.1.trans h3, h4.trans_le ht⟩
      obtain ⟨l, hl, _, ⟨g1, g2⟩, v, hv, rfl⟩ := H.dens _ _ (lt_strictMono hs' ht' h3)
      refine ⟨⟨l, hl⟩, Real.sigmoid (φ l v), ⟨?_, ?_⟩, hB.tile_mem hl hv⟩
      · refine h1.trans ?_
        rw [← sig_lt hs']; exact Real.sigmoid_lt g1
      · refine lt_trans ?_ h4
        rw [← sig_lt ht']; exact Real.sigmoid_lt g2
  obtain ⟨P, h1, h2, h3, h4, h5⟩ := hT.exists_pos
  exact ⟨P, h1, h2, h3, fun l hl => (h4 ⟨l, hl⟩).1, fun l hl => (h4 ⟨l, hl⟩).2, fun l hl => h5 ⟨l, hl⟩⟩

end Run

end IGBlueprint.Lib.N48_4Fin
