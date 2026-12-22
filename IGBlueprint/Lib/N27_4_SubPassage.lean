import IGBlueprint.Lib.N27_4CaptureAgree
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N27_4HeldExit

/-!
# Node 27.4: a passage read on an initial interval of its clock

Local clauses of the gate order, records and caps agree for a passage and an initial part of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-- The same cap with its times moved by the clocks `φ₁` of the old and `φ₂` of the incoming
passage. -/
def _root_.IGBlueprint.RecordCap.reparamTimes (R : RecordCap) (φ₁ φ₂ : ℝ → ℝ) : RecordCap :=
  ⟨R.chart, R.arg, φ₁ R.old, φ₂ R.incoming, φ₂ R.finish⟩

theorem MonoSubPassage.φ_mem_Ioo {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    φ s ∈ Ioo (0 : ℝ) T :=
  ⟨h.hφ0.ge.trans_lt (h.hφ_mono unitInterval.zero_mem ⟨hs.1.le, hs.2.le⟩ hs.1),
   (h.hφ_mono ⟨hs.1.le, hs.2.le⟩ unitInterval.one_mem hs.2).trans_le h.hφ1.le⟩

theorem MonoSubPassage.φ_tendsto_nhds {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝 s) (𝓝 (φ s)) :=
  (h.hφ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)).tendsto

theorem MonoSubPassage.ψ_tendsto_nhds {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝 (φ s)) (𝓝 s) := by
  have hφs := h.φ_mem_Ioo hs
  have hcont : ContinuousAt ψ (φ s) :=
    h.hψ_cont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hφs) Ioo_subset_Icc_self)
  have ht := hcont.tendsto
  rwa [h.hψφ s ⟨hs.1.le, hs.2.le⟩] at ht

theorem MonoSubPassage.gateArc_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    a'.gateArc s ↔ a.gateArc (φ s) := by
  constructor
  · rintro ⟨hs0', _, hinj, hmaps⟩
    have hφs_pos : 0 < φ s := (h.φ_mem_Ioo ⟨hs0', hs1⟩).1
    have hφs_lt1 : φ s < 1 := h.φ_lt_one hs0 hs1
    refine ⟨hφs_pos, hφs_lt1, ?_, ?_⟩
    · intro u hu v hv heq
      have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hvT : v ∈ Icc 0 T := ⟨hv.1, hv.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hψu : ψ u ∈ Icc 0 s :=
        ⟨(h.ψ_maps huT).1, (h.hψ_mono.monotoneOn huT (h.φ_maps ⟨hs0, hs1.le⟩) hu.2).trans (h.hψφ s ⟨hs0, hs1.le⟩).le⟩
      have hψv : ψ v ∈ Icc 0 s :=
        ⟨(h.ψ_maps hvT).1, (h.hψ_mono.monotoneOn hvT (h.φ_maps ⟨hs0, hs1.le⟩) hv.2).trans (h.hψφ s ⟨hs0, hs1.le⟩).le⟩
      have heq' : a'.pos (ψ u) = a'.pos (ψ v) := by
        rw [h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ u huT, h.hφψ v hvT]; exact heq
      have hψeq := hinj hψu hψv heq'
      rw [← h.hφψ u huT, ← h.hφψ v hvT, hψeq]
    · intro u hu
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans (h.φ_maps ⟨hs0, hs1.le⟩).2⟩
      have hψ0 : ψ 0 = 0 := by simpa only [h.hφ0] using h.hψφ 0 unitInterval.zero_mem
      have hψu : ψ u ∈ Ioc 0 s :=
        ⟨hψ0.ge.trans_lt (h.hψ_mono ⟨le_rfl, h.hT.1.le⟩ huT hu.1),
         (h.hψ_mono.monotoneOn huT (h.φ_maps ⟨hs0, hs1.le⟩) hu.2).trans (h.hψφ s ⟨hs0, hs1.le⟩).le⟩
      have h1 := hmaps hψu
      rwa [h.hpos _ (h.ψ_maps huT), h.hφψ u huT] at h1
  · rintro ⟨hφ0', _, hinj, hmaps⟩
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (fun h0 => hφ0'.ne' (by rw [← h0]; exact h.hφ0))
    refine ⟨hs_pos, hs1, ?_, ?_⟩
    · intro u hu v hv heq
      have hu1 : u ∈ unitInterval := ⟨hu.1, hu.2.trans hs1.le⟩
      have hv1 : v ∈ unitInterval := ⟨hv.1, hv.2.trans hs1.le⟩
      rw [h.hpos _ hu1, h.hpos _ hv1] at heq
      have hφu : φ u ∈ Icc 0 (φ s) := ⟨(h.φ_maps hu1).1, h.hφ_mono.monotoneOn hu1 ⟨hs0, hs1.le⟩ hu.2⟩
      have hφv : φ v ∈ Icc 0 (φ s) := ⟨(h.φ_maps hv1).1, h.hφ_mono.monotoneOn hv1 ⟨hs0, hs1.le⟩ hv.2⟩
      have hφeq := hinj hφu hφv heq
      rw [← h.hψφ u hu1, ← h.hψφ v hv1, hφeq]
    · intro u hu
      have hu1 : u ∈ unitInterval := ⟨hu.1.le, hu.2.trans hs1.le⟩
      rw [h.hpos _ hu1]
      exact hmaps ⟨h.hφ0.ge.trans_lt (h.hφ_mono unitInterval.zero_mem hu1 hu.1),
        h.hφ_mono.monotoneOn hu1 ⟨hs0, hs1.le⟩ hu.2⟩

theorem MonoSubPassage.localArc_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    a'.localArc s ↔ a.localArc (φ s) := by
  have hφs := h.φ_mem_Ioo hs
  have hφ_tend := h.φ_tendsto_nhds hs
  have hψ_tend := h.ψ_tendsto_nhds hs
  constructor
  · rintro ⟨d, hd, hIsub, hcont, hinj, hsec⟩
    have hnbhd : ∀ᶠ u in 𝓝 (φ s), u ∈ Ioo 0 T ∧ ψ u ∈ Ioo (s - d) (s + d) :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hφs)
        (hψ_tend (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    obtain ⟨d', hd', hd'_sub⟩ := Metric.eventually_nhds_iff.1 hnbhd
    obtain ⟨d₁, hd₁e⟩ : ∃ x : ℝ, x = d' / 2 := ⟨_, rfl⟩
    have hd₁ : 0 < d₁ := by rw [hd₁e]; exact half_pos hd'
    have hIcc_d₁ : ∀ u ∈ Icc (φ s - d₁) (φ s + d₁), u ∈ Ioo 0 T ∧ ψ u ∈ Icc (s - d) (s + d) := fun u hu => by
      have hdist : dist u (φ s) < d' := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have h1 := hd'_sub hdist
      exact ⟨h1.1, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    refine ⟨d₁, hd₁, fun u hu => by rw [h.hI]; exact ⟨(hIcc_d₁ u hu).1.1, (hIcc_d₁ u hu).1.2.trans_le h.hT.2⟩, ?_, ?_, ?_⟩
    · have hc := hcont.comp (h.hψ_cont.mono fun u hu => Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
        (fun u hu => (hIcc_d₁ u hu).2)
      refine hc.congr fun u hu => ?_
      have huT := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      change a.pos u = a'.pos (ψ u)
      rw [h.hpos _ (h.ψ_maps huT), h.hφψ u huT]
    · intro u hu v hv heq
      have huT := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      have hvT := Ioo_subset_Icc_self (hIcc_d₁ v hv).1
      have heq' : a'.pos (ψ u) = a'.pos (ψ v) := by
        rw [h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ u huT, h.hφψ v hvT]; exact heq
      have hψeq := hinj (hIcc_d₁ u hu).2 (hIcc_d₁ v hv).2 heq'
      rw [← h.hφψ u huT, ← h.hφψ v hvT, hψeq]
    · refine ⟨?_, ?_⟩
      · have hsm : MapsTo (fun p : ℝ × ℝ => (ψ p.1, ψ p.2))
            (secantDomain (Icc (φ s - d₁) (φ s + d₁))) (secantDomain (Icc (s - d) (s + d))) := fun p hp =>
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hψ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        have hc := hsec.1.comp ((h.hψ_cont.comp continuousOn_fst fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1).prodMk
          (h.hψ_cont.comp continuousOn_snd fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)) hsm
        refine hc.congr fun p hp => ?_
        have hp' := hsm hp
        have h1 := hIsub hp'.1; rw [h.hI'] at h1
        have h2 := hIsub hp'.2.1; rw [h.hI'] at h2
        change a.arg p.1 p.2 = a'.arg (ψ p.1) (ψ p.2)
        rw [h.harg (ψ p.1) (ψ p.2) h1.1.le hp'.2.2 h2.2,
          h.hφψ p.1 (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1),
          h.hφψ p.2 (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)]
      · intro p hp
        have hp' : (ψ p.1, ψ p.2) ∈ secantDomain (Icc (s - d) (s + d)) :=
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hψ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        have h1 := hIsub hp'.1; rw [h.hI'] at h1
        have h2 := hIsub hp'.2.1; rw [h.hI'] at h2
        have ha := hsec.2 (ψ p.1, ψ p.2) hp'
        have huT := Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1
        have hvT := Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1
        rw [h.harg (ψ p.1) (ψ p.2) h1.1.le hp'.2.2 h2.2,
          h.hpos _ (h.ψ_maps huT), h.hpos _ (h.ψ_maps hvT), h.hφψ p.1 huT, h.hφψ p.2 hvT] at ha
        exact ha
  · rintro ⟨d, hd, _, hcont, hinj, hsec⟩
    have hnbhd : ∀ᶠ u in 𝓝 s, u ∈ Ioo 0 1 ∧ φ u ∈ Ioo (φ s - d) (φ s + d) :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds hs)
        (hφ_tend (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩))
    obtain ⟨d', hd', hd'_sub⟩ := Metric.eventually_nhds_iff.1 hnbhd
    obtain ⟨d₁, hd₁e⟩ : ∃ x : ℝ, x = d' / 2 := ⟨_, rfl⟩
    have hd₁ : 0 < d₁ := by rw [hd₁e]; exact half_pos hd'
    have hIcc_d₁ : ∀ u ∈ Icc (s - d₁) (s + d₁), u ∈ Ioo 0 1 ∧ φ u ∈ Icc (φ s - d) (φ s + d) := fun u hu => by
      have hdist : dist u s < d' := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have h1 := hd'_sub hdist
      exact ⟨h1.1, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    refine ⟨d₁, hd₁, fun u hu => by rw [h.hI']; exact (hIcc_d₁ u hu).1, ?_, ?_, ?_⟩
    · refine (hcont.comp (h.hφ_cont.mono fun u hu => Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
        (fun u hu => (hIcc_d₁ u hu).2)).congr fun u hu => h.hpos _ (Ioo_subset_Icc_self (hIcc_d₁ u hu).1)
    · intro u hu v hv heq
      have hu1 := Ioo_subset_Icc_self (hIcc_d₁ u hu).1
      have hv1 := Ioo_subset_Icc_self (hIcc_d₁ v hv).1
      rw [h.hpos _ hu1, h.hpos _ hv1] at heq
      have hφeq := hinj (hIcc_d₁ u hu).2 (hIcc_d₁ v hv).2 heq
      rw [← h.hψφ u hu1, ← h.hψφ v hv1, hφeq]
    · refine ⟨?_, ?_⟩
      · have hsm : MapsTo (fun p : ℝ × ℝ => (φ p.1, φ p.2))
            (secantDomain (Icc (s - d₁) (s + d₁))) (secantDomain (Icc (φ s - d) (φ s + d))) := fun p hp =>
          ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
           h.hφ_mono (Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1) (Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1) hp.2.2⟩
        refine (hsec.1.comp ((h.hφ_cont.comp continuousOn_fst fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.1 hp.1).1).prodMk
          (h.hφ_cont.comp continuousOn_snd fun p hp => Ioo_subset_Icc_self (hIcc_d₁ p.2 hp.2.1).1)) hsm).congr fun p hp =>
          h.harg p.1 p.2 (hIcc_d₁ p.1 hp.1).1.1.le hp.2.2 (hIcc_d₁ p.2 hp.2.1).1.2
      · intro p hp
        have h1 := (hIcc_d₁ p.1 hp.1).1; have h2 := (hIcc_d₁ p.2 hp.2.1).1
        rw [h.harg p.1 p.2 h1.1.le hp.2.2 h2.2,
          h.hpos _ (Ioo_subset_Icc_self h1), h.hpos _ (Ioo_subset_Icc_self h2)]
        exact hsec.2 (φ p.1, φ p.2) ⟨(hIcc_d₁ p.1 hp.1).2, (hIcc_d₁ p.2 hp.2.1).2,
          h.hφ_mono (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) hp.2.2⟩

theorem MonoSubPassage.φ_tendsto_gt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[>] s) (𝓝[>] (φ s)) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 hu2
    exact h.hφ_mono ⟨hs.1.le, hs.2.le⟩ ⟨hu2.1.le, hu2.2.le⟩ hu1⟩

theorem MonoSubPassage.ψ_tendsto_gt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝[>] (φ s)) (𝓝[>] s) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.ψ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (h.φ_mem_Ioo hs))] with u hu1 hu2
    rw [← h.hψφ s ⟨hs.1.le, hs.2.le⟩]
    exact h.hψ_mono (h.φ_maps ⟨hs.1.le, hs.2.le⟩) ⟨hu2.1.le, hu2.2.le⟩ hu1⟩

theorem MonoSubPassage.φ_tendsto_lt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[<] s) (𝓝[<] (φ s)) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 hu2
    exact h.hφ_mono ⟨hu2.1.le, hu2.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hu1⟩

theorem MonoSubPassage.ψ_tendsto_lt {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto ψ (𝓝[<] (φ s)) (𝓝[<] s) :=
  tendsto_nhdsWithin_iff.2 ⟨(h.ψ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (h.φ_mem_Ioo hs))] with u hu1 hu2
    rw [← h.hψφ s ⟨hs.1.le, hs.2.le⟩]
    exact h.hψ_mono ⟨hu2.1.le, hu2.2.le⟩ (h.φ_maps ⟨hs.1.le, hs.2.le⟩) hu1⟩

theorem MonoSubPassage.onSide_iff {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ s t : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a'.onSide b' s t e ↔ a.onSide b (φ₁ s) (φ₂ t) e := by
  have hpair_iff : a'.pairedAt b' s t ↔ a.pairedAt b (φ₁ s) (φ₂ t) := by
    unfold Passage.pairedAt
    rw [ha.localArc_iff hs, hb.localArc_iff ht, ha.hpos s ⟨hs.1.le, hs.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]
  have hstr_iff : ∀ f : Flattening, f.straight a' s ↔ f.straight a (φ₁ s) := fun f => by
    unfold Flattening.straight
    rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
    constructor
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 T₁ ∩ ψ₁ ⁻¹' (N ∩ Ioo 0 1),
        Filter.inter_mem (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs))
          ((ha.ψ_tendsto_nhds hs) (Filter.inter_mem hN (isOpen_Ioo.mem_nhds hs))), ?_, ?_⟩
      · intro u ⟨huT, huN, _⟩ v ⟨hvT, hvN, _⟩ huv
        have hlt : (f.F (a'.pos (ψ₁ u))).re < (f.F (a'.pos (ψ₁ v))).re := hmono huN hvN (ha.hψ_mono ⟨huT.1.le, huT.2.le⟩ ⟨hvT.1.le, hvT.2.le⟩ huv)
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hpos _ (ha.ψ_maps ⟨hvT.1.le, hvT.2.le⟩),
          ha.hφψ u ⟨huT.1.le, huT.2.le⟩, ha.hφψ v ⟨hvT.1.le, hvT.2.le⟩] at hlt
      · intro u ⟨huT, huN, _⟩
        have h1 := him (ψ₁ u) huN
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at h1
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 1 ∩ φ₁ ⁻¹' N,
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((ha.φ_tendsto_nhds hs) hN), ?_, ?_⟩
      · intro u ⟨huI, huN⟩ v ⟨hvI, hvN⟩ huv
        change (f.F (a'.pos u)).re < (f.F (a'.pos v)).re
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩, ha.hpos _ ⟨hvI.1.le, hvI.2.le⟩]
        exact hmono huN hvN (ha.hφ_mono ⟨huI.1.le, huI.2.le⟩ ⟨hvI.1.le, hvI.2.le⟩ huv)
      · intro u ⟨huI, huN⟩
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]; exact him (φ₁ u) huN
  constructor
  · rintro ⟨hp, f, hsf, hht⟩
    refine ⟨hpair_iff.1 hp, f, (hstr_iff f).1 hsf, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht), (hb.ψ_tendsto_nhds ht) hht] with u huT hu1
    unfold Flattening.height at hu1 ⊢
    have hu2 : 0 ≤ -e.sign * (f.F (b'.pos (ψ₂ u))).im := hu1
    rwa [hb.hpos _ (hb.ψ_maps ⟨huT.1.le, huT.2.le⟩), hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu2
  · rintro ⟨hp, f, hsf, hht⟩
    refine ⟨hpair_iff.2 hp, f, (hstr_iff f).2 hsf, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht, (hb.φ_tendsto_nhds ht) hht] with u huI hu1
    unfold Flattening.height at hu1 ⊢
    rwa [hb.hpos _ ⟨huI.1.le, huI.2.le⟩]

theorem MonoSubPassage.signed_iff {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ k s t d : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    a'.signed b' k s t e d ↔ a.signed b k (φ₁ s) (φ₂ t) e d := by
  have hpair_iff : a'.pairedAt b' s t ↔ a.pairedAt b (φ₁ s) (φ₂ t) := by
    unfold Passage.pairedAt
    rw [ha.localArc_iff hs, hb.localArc_iff ht, ha.hpos s ⟨hs.1.le, hs.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]
  have hstr_iff : ∀ f : Flattening, f.straight a' s ↔ f.straight a (φ₁ s) := fun f => by
    unfold Flattening.straight
    rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
    constructor
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 T₁ ∩ ψ₁ ⁻¹' (N ∩ Ioo 0 1),
        Filter.inter_mem (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs))
          ((ha.ψ_tendsto_nhds hs) (Filter.inter_mem hN (isOpen_Ioo.mem_nhds hs))), ?_, ?_⟩
      · intro u ⟨huT, huN, _⟩ v ⟨hvT, hvN, _⟩ huv
        have hlt : (f.F (a'.pos (ψ₁ u))).re < (f.F (a'.pos (ψ₁ v))).re := hmono huN hvN (ha.hψ_mono ⟨huT.1.le, huT.2.le⟩ ⟨hvT.1.le, hvT.2.le⟩ huv)
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hpos _ (ha.ψ_maps ⟨hvT.1.le, hvT.2.le⟩),
          ha.hφψ u ⟨huT.1.le, huT.2.le⟩, ha.hφψ v ⟨hvT.1.le, hvT.2.le⟩] at hlt
      · intro u ⟨huT, huN, _⟩
        have h1 := him (ψ₁ u) huN
        rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at h1
    · rintro ⟨hL, hf0, N, hN, hmono, him⟩
      refine ⟨hL, hf0, Ioo 0 1 ∩ φ₁ ⁻¹' N,
        Filter.inter_mem (isOpen_Ioo.mem_nhds hs) ((ha.φ_tendsto_nhds hs) hN), ?_, ?_⟩
      · intro u ⟨huI, huN⟩ v ⟨hvI, hvN⟩ huv
        change (f.F (a'.pos u)).re < (f.F (a'.pos v)).re
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩, ha.hpos _ ⟨hvI.1.le, hvI.2.le⟩]
        exact hmono huN hvN (ha.hφ_mono ⟨huI.1.le, huI.2.le⟩ ⟨hvI.1.le, hvI.2.le⟩ huv)
      · intro u ⟨huI, huN⟩
        rw [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]; exact him (φ₁ u) huN
  constructor
  · rintro ⟨hp, f, hsf, ⟨hf1, hf2⟩, m, n, ⟨hb1, hb2⟩, hd⟩
    refine ⟨hpair_iff.1 hp, f, (hstr_iff f).1 hsf, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, by rw [← ha.hoff, ← hb.hoff]; exact hd⟩
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht)),
        (hb.ψ_tendsto_lt ht) hf1] with u huT hu1
      unfold Flattening.height at hu1 ⊢
      have hu2 : 0 ≤ -e.sign * (f.F (b'.pos (ψ₂ u))).im := hu1
      rwa [hb.hpos _ (hb.ψ_maps ⟨huT.1.le, huT.2.le⟩), hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu2
    · rw [Filter.frequently_iff] at hf2 ⊢
      intro U hU
      obtain ⟨v, ⟨hvU, hvI⟩, hvp⟩ := hf2 (Filter.inter_mem ((hb.φ_tendsto_lt ht) hU)
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)))
      refine ⟨φ₂ v, hvU, ?_⟩
      unfold Flattening.height at hvp ⊢
      rwa [hb.hpos _ ⟨hvI.1.le, hvI.2.le⟩] at hvp
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs)),
        (ha.ψ_tendsto_gt hs) (Filter.inter_mem hb1 (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs))))] with u huT ⟨hu1, hugt, huI⟩
      unfold Flattening.angle at hu1 ⊢
      change a'.arg s (ψ₁ u) + f.L (a'.pos s) (a'.pos (ψ₁ u)) = fullTurn * ↑m at hu1
      rw [ha.harg s (ψ₁ u) hs.1.le hugt huI.2,
        ha.hpos s ⟨hs.1.le, hs.2.le⟩, ha.hpos (ψ₁ u) ⟨huI.1.le, huI.2.le⟩,
        ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
      exact hu1
    · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht)),
        (hb.ψ_tendsto_lt ht) (Filter.inter_mem hb2 (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht))))] with u huT ⟨hu1, hult, huI⟩
      unfold Flattening.angle at hu1 ⊢
      change b'.arg (ψ₂ u) t + f.L (b'.pos (ψ₂ u)) (b'.pos t) =
        Flattening.halfArg e (-f.F (b'.pos (ψ₂ u))) + fullTurn * ↑n at hu1
      rw [hb.harg (ψ₂ u) t huI.1.le hult ht.2,
        hb.hpos (ψ₂ u) ⟨huI.1.le, huI.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩,
        hb.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu1
      exact hu1
  · rintro ⟨hp, f, hsf, ⟨hf1, hf2⟩, m, n, ⟨hb1, hb2⟩, hd⟩
    refine ⟨hpair_iff.2 hp, f, (hstr_iff f).2 hsf, ⟨?_, ?_⟩, m, n, ⟨?_, ?_⟩, by rw [ha.hoff, hb.hoff]; exact hd⟩
    · filter_upwards [(hb.φ_tendsto_lt ht) hf1, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)] with u hu1 huI
      unfold Flattening.height at hu1 ⊢
      rwa [hb.hpos _ ⟨huI.1.le, huI.2.le⟩]
    · rw [Filter.frequently_iff] at hf2 ⊢
      intro U hU
      obtain ⟨v, ⟨hvU, hvT⟩, hvp⟩ := hf2 (Filter.inter_mem ((hb.ψ_tendsto_lt ht) hU)
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht))))
      refine ⟨ψ₂ v, hvU, ?_⟩
      unfold Flattening.height at hvp ⊢
      rwa [hb.hpos _ (hb.ψ_maps ⟨hvT.1.le, hvT.2.le⟩), hb.hφψ v ⟨hvT.1.le, hvT.2.le⟩]
    · filter_upwards [(ha.φ_tendsto_gt hs) hb1, self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)]
        with u hu1 hgt huI
      unfold Flattening.angle at hu1 ⊢
      rwa [ha.harg s u hs.1.le hgt huI.2, ha.hpos s ⟨hs.1.le, hs.2.le⟩, ha.hpos u ⟨huI.1.le, huI.2.le⟩]
    · filter_upwards [(hb.φ_tendsto_lt ht) hb2, self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht)]
        with u hu1 hlt huI
      unfold Flattening.angle at hu1 ⊢
      rwa [hb.harg u t huI.1.le hlt ht.2, hb.hpos u ⟨huI.1.le, huI.2.le⟩, hb.hpos t ⟨ht.1.le, ht.2.le⟩]

theorem MonoSubPassage.returning_iff {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ} {K : Set ℂ}
    (ha : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    a'.returning s K ↔ a.returning (φ s) K := by
  unfold Passage.returning
  rw [ha.hpos s ⟨hs.1.le, hs.2.le⟩]
  constructor
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs)),
      (ha.ψ_tendsto_lt hs) hev] with u huT hu1
    have hu2 : a'.pos (ψ u) ∉ K := hu1
    rwa [ha.hpos _ (ha.ψ_maps ⟨huT.1.le, huT.2.le⟩), ha.hφψ u ⟨huT.1.le, huT.2.le⟩] at hu2
  · rintro ⟨hm, hev⟩
    refine ⟨hm, ?_⟩
    filter_upwards [(ha.φ_tendsto_lt hs) hev, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with u hu1 huI
    rwa [ha.hpos _ ⟨huI.1.le, huI.2.le⟩]

/-- The incoming piece seen in the chart does not depend on the clock. -/
theorem MonoSubPassage.recordCap_segment_reparam {b' b : Passage} {φ₁ φ₂ ψ₂ : ℝ → ℝ} {T₂ : ℝ}
    (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hinc : 0 ≤ R.incoming) (hfin : R.finish ≤ 1) (hlt : R.incoming < R.finish)
    (hcont : ContinuousOn (fun t => pt (R.chart.inv (b.pos (φ₂ R.incoming + t * (φ₂ R.finish - φ₂ R.incoming)))))
      unitInterval) :
    (R.reparamTimes φ₁ φ₂).segment b = R.segment b' := by
  have hφ_lt : φ₂ R.incoming < φ₂ R.finish :=
    hb.hφ_mono ⟨hinc, hlt.le.trans hfin⟩ ⟨hinc.trans hlt.le, hfin⟩ hlt
  let g_rep : ℝ → ℝ := fun t =>
    (φ₂ (R.incoming + t * (R.finish - R.incoming)) - φ₂ R.incoming) / (φ₂ R.finish - φ₂ R.incoming)
  have hmaps : ∀ t ∈ unitInterval, g_rep t ∈ unitInterval := fun t ht => by
    have ht_in : R.incoming + t * (R.finish - R.incoming) ∈ unitInterval :=
      ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hge : φ₂ R.incoming ≤ φ₂ (R.incoming + t * (R.finish - R.incoming)) :=
      hb.hφ_mono.monotoneOn ⟨hinc, hlt.le.trans hfin⟩ ht_in (by nlinarith [ht.1])
    have hle : φ₂ (R.incoming + t * (R.finish - R.incoming)) ≤ φ₂ R.finish :=
      hb.hφ_mono.monotoneOn ht_in ⟨hinc.trans hlt.le, hfin⟩ (by nlinarith [ht.2])
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hin : ∀ t ∈ unitInterval, R.incoming + t * (R.finish - R.incoming) ∈ unitInterval :=
    fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hcont_g : ContinuousOn g_rep unitInterval :=
    ((hb.hφ_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht => hin t ht).sub continuousOn_const).div_const _
  have hmono_g : MonotoneOn g_rep unitInterval := fun t₁ ht₁ t₂ ht₂ h12 => by
    have h1 : R.incoming + t₁ * (R.finish - R.incoming) ∈ unitInterval := ⟨by nlinarith [ht₁.1], by nlinarith [ht₁.2]⟩
    have h2 : R.incoming + t₂ * (R.finish - R.incoming) ∈ unitInterval := ⟨by nlinarith [ht₂.1], by nlinarith [ht₂.2]⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hb.hφ_mono.monotoneOn h1 h2 (by nlinarith)) _) (by linarith)
  have hg0 : g_rep 0 = 0 := by simp [g_rep]
  have hg1 : g_rep 1 = 1 := by simp [g_rep, div_self (sub_pos.2 hφ_lt).ne']
  have hcomp := N5_2.ofFun_comp hcont hmaps hcont_g hmono_g hg0 hg1
  have hpt : ∀ t ∈ unitInterval,
      pt (R.chart.inv (b'.pos (R.incoming + t * (R.finish - R.incoming)))) =
        ((fun t => pt (R.chart.inv (b.pos (φ₂ R.incoming +
          t * (φ₂ R.finish - φ₂ R.incoming))))) ∘ g_rep) t := fun t ht => by
    have heq : φ₂ R.incoming + g_rep t * (φ₂ R.finish - φ₂ R.incoming) =
        φ₂ (R.incoming + t * (R.finish - R.incoming)) := by
      change φ₂ R.incoming + (φ₂ (R.incoming + t * (R.finish - R.incoming)) - φ₂ R.incoming) /
        (φ₂ R.finish - φ₂ R.incoming) * (φ₂ R.finish - φ₂ R.incoming) = _
      rw [div_mul_cancel₀ _ (sub_pos.2 hφ_lt).ne']
      ring
    change _ = pt (R.chart.inv (b.pos (φ₂ R.incoming +
      g_rep t * (φ₂ R.finish - φ₂ R.incoming))))
    rw [heq, hb.hpos _ (hin t ht)]
  exact hcomp.symm.trans (N1_2.ofFun_congr hpt).symm

theorem MonoSubPassage.φ_nonneg {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ φ s :=
  (h.φ_maps hs).1

theorem MonoSubPassage.image_Icc {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) :
    a.pos '' Icc (φ u) (φ v) = a'.pos '' Icc u v := by
  ext w
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrT : r ∈ Icc 0 T := ⟨(h.φ_maps hu).1.trans hr.1, hr.2.trans (h.φ_maps hv).2⟩
    exact ⟨ψ r, ⟨(h.hψφ u hu).ge.trans (h.hψ_mono.monotoneOn (h.φ_maps hu) hrT hr.1),
      (h.hψ_mono.monotoneOn hrT (h.φ_maps hv) hr.2).trans (h.hψφ v hv).le⟩, by
        rw [h.hpos _ (h.ψ_maps hrT), h.hφψ r hrT]⟩
  · rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ unitInterval := ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩
    exact ⟨φ r, ⟨h.hφ_mono.monotoneOn hu hr1 hr.1, h.hφ_mono.monotoneOn hr1 hv hr.2⟩,
      (h.hpos r hr1).symm⟩

theorem MonoSubPassage.image_Ioc {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) :
    a.pos '' Ioc (φ u) (φ v) = a'.pos '' Ioc u v := by
  ext w
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrT : r ∈ Icc 0 T := ⟨(h.φ_maps hu).1.trans hr.1.le, hr.2.trans (h.φ_maps hv).2⟩
    exact ⟨ψ r, ⟨(h.hψφ u hu).ge.trans_lt (h.hψ_mono (h.φ_maps hu) hrT hr.1),
      (h.hψ_mono.monotoneOn hrT (h.φ_maps hv) hr.2).trans (h.hψφ v hv).le⟩, by
        rw [h.hpos _ (h.ψ_maps hrT), h.hφψ r hrT]⟩
  · rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ unitInterval := ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩
    exact ⟨φ r, ⟨h.hφ_mono hu hr1 hr.1, h.hφ_mono.monotoneOn hr1 hv hr.2⟩, (h.hpos r hr1).symm⟩

theorem MonoSubPassage.image_Ico {a' a : Passage} {φ ψ : ℝ → ℝ} {T : ℝ}
    (h : MonoSubPassage a' a φ ψ T) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval) :
    a.pos '' Ico (φ u) (φ v) = a'.pos '' Ico u v := by
  ext w
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hrT : r ∈ Icc 0 T := ⟨(h.φ_maps hu).1.trans hr.1, hr.2.le.trans (h.φ_maps hv).2⟩
    exact ⟨ψ r, ⟨(h.hψφ u hu).ge.trans (h.hψ_mono.monotoneOn (h.φ_maps hu) hrT hr.1),
      (h.hψ_mono hrT (h.φ_maps hv) hr.2).trans_le (h.hψφ v hv).le⟩, by
        rw [h.hpos _ (h.ψ_maps hrT), h.hφψ r hrT]⟩
  · rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ unitInterval := ⟨hu.1.trans hr.1, hr.2.le.trans hv.2⟩
    exact ⟨φ r, ⟨h.hφ_mono.monotoneOn hu hr1 hr.1, h.hφ_mono hr1 hv hr.2⟩, (h.hpos r hr1).symm⟩

theorem MonoSubPassage.recordCap_covers_reparam {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ s t : ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hold : R.old ∈ unitInterval) (hinc : 0 ≤ R.incoming) (hs : s ∈ unitInterval)
    (ht : t ∈ unitInterval) (hfin : R.finish ∈ unitInterval) (hcov : R.covers a' b' s t) :
    (R.reparamTimes φ₁ φ₂).covers a b (φ₁ s) (φ₂ t) := by
  obtain ⟨h1, ⟨h2, h3⟩, heq, hmem⟩ := hcov
  refine ⟨ha.hφ_mono.monotoneOn hold hs h1,
    ⟨hb.hφ_mono.monotoneOn ⟨hinc, h2.trans ht.2⟩ ht h2, hb.hφ_mono ht hfin h3⟩, ?_, ?_⟩
  · rw [← ha.hpos s hs, ← hb.hpos t ht]
    exact heq
  · rw [← ha.hpos s hs]
    exact hmem

theorem MonoSubPassage.realizes_reparam {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ s t : ℝ} {e : Side} {V : Sector} {x y : ℝ → ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : V.realizes e a' b' s t x y) :
    V.realizes e a b (φ₁ s) (φ₂ t) (x ∘ ψ₁) (y ∘ ψ₂) := by
  obtain ⟨hVr, hVc, hVi, hVd, hVL, hfa0, hfb0, htx, hty, hfx, hfy⟩ := h
  refine ⟨hVr, hVc, hVi, hVd, hVL, hfa0.trans (ha.hpos s ⟨hs.1.le, hs.2.le⟩),
    hfb0.trans (hb.hpos t ⟨ht.1.le, ht.2.le⟩), htx.comp (ha.ψ_tendsto_gt hs),
    hty.comp (hb.ψ_tendsto_lt ht), ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (ha.φ_mem_Ioo hs)),
      (ha.ψ_tendsto_gt hs).eventually hfx] with r hrT hr
    have hrm : r ∈ Icc 0 T₁ := ⟨hrT.1.le, hrT.2.le⟩
    refine ⟨hr.1, hr.2.trans ?_⟩
    rw [ha.hpos _ (ha.ψ_maps hrm), ha.hφψ r hrm]
  · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo ht)),
      (hb.ψ_tendsto_lt ht).eventually hfy] with r hrT hr
    have hrm : r ∈ Icc 0 T₂ := ⟨hrT.1.le, hrT.2.le⟩
    refine ⟨hr.1, hr.2.trans ?_⟩
    rw [hb.hpos _ (hb.ψ_maps hrm), hb.hφψ r hrm]

theorem MonoSubPassage.recordCap_valid_reparam {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hval : R.valid e a' b') :
    (R.reparamTimes φ₁ φ₂).valid e a b := by
  obtain ⟨hr2, hlift, ha_old, hb_fin, hinc, ⟨x, y, hreal, hcal⟩, hmapsH,
    ⟨u, hu1, hau, hdisj, hopp⟩, hray, hball, hcirc⟩ := hval
  have hold1 : R.old ∈ Ioo (0 : ℝ) 1 := ⟨ha_old.1, ha_old.2.1⟩
  have hinc1 : R.incoming ∈ Ioo (0 : ℝ) 1 := ⟨hinc.1, hinc.2.trans hb_fin.2.1⟩
  have hold_u : R.old ∈ unitInterval := ⟨hold1.1.le, hold1.2.le⟩
  have hinc_u : R.incoming ∈ unitInterval := ⟨hinc1.1.le, hinc1.2.le⟩
  have hfin_u : R.finish ∈ unitInterval := ⟨hb_fin.1.le, hb_fin.2.1.le⟩
  have hu_u : u ∈ unitInterval := ⟨hau.1.le, hau.2.1.le⟩
  have h0u : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hA : a.pos '' Icc 0 (φ₁ u) = a'.pos '' Icc 0 u := by
    simpa only [ha.hφ0] using ha.image_Icc h0u hu_u
  have hB : b.pos '' Icc 0 (φ₂ R.incoming) = b'.pos '' Icc 0 R.incoming := by
    simpa only [hb.hφ0] using hb.image_Icc h0u hinc_u
  have hC : b.pos '' Ico 0 (φ₂ R.incoming) = b'.pos '' Ico 0 R.incoming := by
    simpa only [hb.hφ0] using hb.image_Ico h0u hinc_u
  have hD := ha.image_Ioc hold_u hu_u
  refine ⟨hr2, hlift, (ha.gateArc_iff ha_old.1.le ha_old.2.1).1 ha_old,
    (hb.gateArc_iff hb_fin.1.le hb_fin.2.1).1 hb_fin,
    ⟨(hb.φ_mem_Ioo hinc1).1, hb.hφ_mono hinc_u hfin_u hinc.2⟩,
    ⟨x ∘ ψ₁, y ∘ ψ₂, ha.realizes_reparam hb hold1 hinc1 hreal, ?_⟩, hmapsH,
    ⟨φ₁ u, ha.hφ_mono hold_u hu_u hu1, (ha.gateArc_iff hau.1.le hau.2.1).1 hau,
      hdisj.mono_right (union_subset_union hA.subset hB.subset), hopp.trans hD.symm.subset⟩,
    hray.trans hC.symm.subset, ?_, ?_⟩
  · have hI : ∀ᶠ v in 𝓝[<] R.incoming, v ∈ Ioo (0 : ℝ) 1 :=
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hinc1)
    have hlt : ∀ᶠ v in 𝓝[<] R.incoming, v ∈ Iio R.incoming := self_mem_nhdsWithin
    have h1 := (hb.ψ_tendsto_lt hinc1).eventually (hcal.and (hlt.and hI))
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds (hb.φ_mem_Ioo hinc1)), h1]
      with v hvT hv
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have h2 : b'.arg (ψ₂ v) R.incoming = b.arg v (φ₂ R.incoming) := by
      rw [hb.harg (ψ₂ v) R.incoming hv3.1.le hv2 hinc1.2, hb.hφψ v ⟨hvT.1.le, hvT.2.le⟩]
    exact (congrArg (fun z => z - R.chart.turn (y (ψ₂ v)) 0) h2.symm).trans hv1
  · intro t ht
    have ht1 : φ₂ R.incoming ≤ t := ht.1
    have ht2 : t < φ₂ R.finish := ht.2
    have htT : t ∈ Icc 0 T₂ := ⟨(hb.φ_maps hinc_u).1.trans ht1, ht2.le.trans (hb.φ_maps hfin_u).2⟩
    have h1 := hball (ψ₂ t)
      ⟨(hb.hψφ R.incoming hinc_u).ge.trans (hb.hψ_mono.monotoneOn (hb.φ_maps hinc_u) htT ht1),
       (hb.hψ_mono htT (hb.φ_maps hfin_u) ht2).trans_le (hb.hψφ R.finish hfin_u).le⟩
    rw [hb.hpos _ (hb.ψ_maps htT), hb.hφψ t htT] at h1
    exact h1
  · have h1 := hcirc
    rw [hb.hpos R.finish hfin_u] at h1
    exact h1

/-- The inverse of the chart of a valid cap is continuous along the incoming piece. -/
theorem continuousOn_segment {R : RecordCap} {e : Side} {a b : Passage} (hval : R.valid e a b)
    (hb : ContinuousOn b.pos (Ico 0 1)) :
    ContinuousOn (fun t => pt (R.chart.inv (b.pos (R.incoming + t * (R.finish - R.incoming)))))
      unitInterval := by
  obtain ⟨hr, -, -, hfin, hinc, ⟨x, y, hreal, -⟩, -, -, -, hball, hcirc⟩ := hval
  obtain ⟨-, hc, hi, -⟩ := hreal
  have hK : IsCompact (closure (halfDisk R.chart.r)) :=
    (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  have hsub : ∀ z : ℂ, z ∈ closure H → ‖z‖ ≤ 1 → z ∈ closure (halfDisk R.chart.r) := fun z hz h1 => by
    refine Metric.isOpen_ball.closure_inter ⟨hz, ?_⟩
    rw [mem_ball_zero_iff, hr]
    linarith
  have hmem : ∀ s ∈ Icc R.incoming R.finish,
      b.pos s ∈ R.chart.f '' closure (halfDisk R.chart.r) := fun s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · obtain ⟨z, hz, hzs⟩ := hball s ⟨hs.1, h1⟩
      exact ⟨z, hsub z hz.1 (mem_ball_zero_iff.1 hz.2).le, hzs⟩
    · obtain ⟨z, hz, hzs⟩ := hcirc
      rw [h1]
      exact ⟨z, hsub z hz.1 (mem_sphere_zero_iff_norm.1 hz.2).le, hzs⟩
  have hinv : ContinuousOn R.chart.inv (R.chart.f '' closure (halfDisk R.chart.r)) := by
    refine (N27_4HeldCut.continuousOn_invFunOn hK hc hi).congr fun w hw => ?_
    have h1 : R.chart.inv w ∈ closure (halfDisk R.chart.r) ∧ R.chart.f (R.chart.inv w) = w :=
      Classical.epsilon_spec (p := fun z => z ∈ closure (halfDisk R.chart.r) ∧ R.chart.f z = w) hw
    exact hi h1.1 (Function.invFunOn_mem hw) (h1.2.trans (Function.invFunOn_eq hw).symm)
  have hline : ∀ t ∈ unitInterval,
      R.incoming + t * (R.finish - R.incoming) ∈ Icc R.incoming R.finish := fun t ht => by
    have h1 : 0 ≤ R.finish - R.incoming := (sub_pos.2 hinc.2).le
    have h2 := mul_nonneg ht.1 h1
    have h3 := mul_le_of_le_one_left h1 ht.2
    exact ⟨by linarith, by linarith⟩
  have hbc : ContinuousOn (fun t => b.pos (R.incoming + t * (R.finish - R.incoming)))
      unitInterval :=
    hb.comp (by fun_prop) fun t ht =>
      ⟨hinc.1.le.trans (hline t ht).1, (hline t ht).2.trans_lt hfin.2.1⟩
  exact OnePoint.continuous_coe.comp_continuousOn
    (hinv.comp hbc fun t ht => hmem _ (hline t ht))

/-- If no open piece of `a'` lies on `b'`, then `a` and `b` have no common piece near the
corresponding times. -/
theorem MonoSubPassage.noCommonNear_of_noCommonSubarc {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ}
    {T₁ T₂ s t : ℝ}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂)
    (ha_cont : ContinuousOn a.pos (Ioo 0 1)) (hb_cont : ContinuousOn b.pos (Ico 0 1))
    (hb_inj : InjOn b.pos (Ico 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hno : ∀ u₁ ∈ Ioo (0 : ℝ) 1, ∀ u₂ ∈ Ioo (0 : ℝ) 1, u₁ < u₂ →
      ∃ u ∈ Ioo u₁ u₂, a'.pos u ∉ b'.pos '' Icc 0 1) :
    a.noCommonNear b (φ₁ s) (φ₂ t) := by
  have hφs := ha.φ_mem_Ioo hs
  have hφt := hb.φ_mem_Ioo ht
  refine ⟨Ioo 0 T₁, isOpen_Ioo.mem_nhds hφs, Ioo 0 T₂, isOpen_Ioo.mem_nhds hφt, ?_⟩
  intro p' hp' q' hq' hsame
  obtain ⟨u, huI, v, hvI, hpu, hqv, hpiece⟩ := hsame
  rw [ha.hI] at huI; rw [hb.hI] at hvI
  have hca : ContinuousOn (fun x : ℝ => pt (a.pos (p' + (u - p') * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      (ha_cont.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hp'.1, hpu, hx.1], by nlinarith [huI.2, hpu, hx.2]⟩)
  have hcb : ContinuousOn (fun x : ℝ => pt (b.pos (q' + (v - q') * x))) unitInterval :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hb_cont.mono Ioo_subset_Ico_self).comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun x hx => ⟨by nlinarith [hq'.1, hqv, hx.1], by nlinarith [hvI.2, hqv, hx.2]⟩)
  have htr_eq : (a.piece p' u).trace = (b.piece q' v).trace := congrArg Curve.trace hpiece
  rw [Passage.piece, Passage.piece, N5_2.trace_ofFun hca, N5_2.trace_ofFun hcb] at htr_eq
  have hstart_eq : a.pos p' = b.pos q' := by
    have hs1 : (a.piece p' u).start = pt (a.pos p') := by
      refine (N4_3Rep.start_ofFun hca).trans ?_
      simp only [mul_zero, add_zero]
    have hs2 : (b.piece q' v).start = pt (b.pos q') := by
      refine (N4_3Rep.start_ofFun hcb).trans ?_
      simp only [mul_zero, add_zero]
    exact OnePoint.coe_injective (hs1.symm.trans ((congrArg Curve.start hpiece).trans hs2))
  let q_mid := min v ((q' + T₂) / 2)
  have hq_mid_gt : q' < q_mid := lt_min hqv (by linarith [hq'.2])
  have hq_mid_leT : q_mid ≤ T₂ := (min_le_right _ _).trans (by linarith [hq'.2])
  have hK_cl : IsClosed (b.pos '' Icc q_mid v) :=
    (isCompact_Icc.image_of_continuousOn (hb_cont.mono fun y hy =>
      ⟨(hq'.1.trans hq_mid_gt).le.trans hy.1, hy.2.trans_lt hvI.2⟩)).isClosed
  have hnot_K : a.pos p' ∉ b.pos '' Icc q_mid v := by
    rintro ⟨y, hy, hy_eq⟩
    rw [hstart_eq] at hy_eq
    have heq := hb_inj ⟨(hq'.1.trans hq_mid_gt).le.trans hy.1, hy.2.trans_lt hvI.2⟩
      ⟨hq'.1.le, hq'.2.trans_le hb.hT.2⟩ hy_eq
    linarith [hy.1]
  have ha_cont_p' : ContinuousAt a.pos p' :=
    ha_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨hp'.1, hp'.2.trans_le ha.hT.2⟩)
  have hev_notK : ∀ᶠ r in 𝓝 p', a.pos r ∉ b.pos '' Icc q_mid v :=
    ha_cont_p'.tendsto (hK_cl.isOpen_compl.mem_nhds hnot_K)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1 hev_notK
  let u₁ := min (min u T₁) (p' + δ / 2)
  have hu₁_gt : p' < u₁ := lt_min (lt_min hpu hp'.2) (by linarith)
  have hu₁_ltT : u₁ ≤ T₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hψp' : ψ₁ p' ∈ Ioo (0 : ℝ) 1 := by
    have hψ0 : ψ₁ 0 = 0 := by simpa only [ha.hφ0] using ha.hψφ 0 unitInterval.zero_mem
    have hψT : ψ₁ T₁ = 1 := by simpa only [ha.hφ1] using ha.hψφ 1 unitInterval.one_mem
    exact ⟨hψ0.ge.trans_lt (ha.hψ_mono ⟨le_rfl, ha.hT.1.le⟩ ⟨hp'.1.le, hp'.2.le⟩ hp'.1),
           (ha.hψ_mono ⟨hp'.1.le, hp'.2.le⟩ ⟨ha.hT.1.le, le_rfl⟩ hp'.2).trans_le hψT.le⟩
  obtain ⟨u₂, hu₂e⟩ : ∃ x : ℝ, x = (p' + u₁) / 2 := ⟨_, rfl⟩
  have hu₂_gt : p' < u₂ := by linarith
  have hu₂_lt : u₂ < u₁ := by linarith
  have hψu₂ : ψ₁ u₂ ∈ Ioo (0 : ℝ) 1 := by
    have hψ0 : ψ₁ 0 = 0 := by simpa only [ha.hφ0] using ha.hψφ 0 unitInterval.zero_mem
    have hψT : ψ₁ T₁ = 1 := by simpa only [ha.hφ1] using ha.hψφ 1 unitInterval.one_mem
    exact ⟨hψ0.ge.trans_lt (ha.hψ_mono ⟨le_rfl, ha.hT.1.le⟩ ⟨(hp'.1.trans hu₂_gt).le, (hu₂_lt.le.trans hu₁_ltT)⟩ (hp'.1.trans hu₂_gt)),
           (ha.hψ_mono ⟨(hp'.1.trans hu₂_gt).le, (hu₂_lt.le.trans hu₁_ltT)⟩ ⟨ha.hT.1.le, le_rfl⟩ (hu₂_lt.trans_le hu₁_ltT)).trans_le hψT.le⟩
  have hψ_lt : ψ₁ p' < ψ₁ u₂ := ha.hψ_mono ⟨hp'.1.le, hp'.2.le⟩ ⟨(hp'.1.trans hu₂_gt).le, hu₂_lt.le.trans hu₁_ltT⟩ hu₂_gt
  obtain ⟨r, hr_ioo, hr_not⟩ := hno (ψ₁ p') hψp' (ψ₁ u₂) hψu₂ hψ_lt
  apply hr_not
  have hr1 : r ∈ unitInterval := ⟨(hψp'.1.trans hr_ioo.1).le, (hr_ioo.2.trans hψu₂.2).le⟩
  have hφr_gt : p' < φ₁ r := (ha.hφψ p' ⟨hp'.1.le, hp'.2.le⟩).ge.trans_lt (ha.hφ_mono ⟨hψp'.1.le, hψp'.2.le⟩ hr1 hr_ioo.1)
  have hφr_lt : φ₁ r < u₂ := (ha.hφ_mono hr1 ⟨hψu₂.1.le, hψu₂.2.le⟩ hr_ioo.2).trans_le (ha.hφψ u₂ ⟨(hp'.1.trans hu₂_gt).le, hu₂_lt.le.trans hu₁_ltT⟩).le
  have hφr_le_u : φ₁ r ≤ u := hφr_lt.le.trans (hu₂_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hlam : (φ₁ r - p') / (u - p') ∈ unitInterval :=
    ⟨(div_pos (by linarith) (by linarith)).le, (div_le_one (by linarith)).2 (by linarith)⟩
  have hmem_a : pt (a.pos (φ₁ r)) ∈ (fun x => pt (a.pos (p' + (u - p') * x))) '' unitInterval :=
    ⟨(φ₁ r - p') / (u - p'), hlam, by congr 1; field_simp [(sub_pos.2 hpu).ne']; ring⟩
  rw [htr_eq] at hmem_a
  obtain ⟨y, hy, hy_eq⟩ := hmem_a
  let q_r := q' + (v - q') * y
  have hqr_eq : b.pos q_r = a.pos (φ₁ r) := OnePoint.coe_injective hy_eq
  have hqr_le_v : q_r ≤ v := by dsimp [q_r]; nlinarith [hy.2]
  have hqr_ge_q' : q' ≤ q_r := by dsimp [q_r]; nlinarith [hy.1]
  have hqr_lt_mid : q_r < q_mid := by
    by_contra hge; push_neg at hge
    have hdist : dist (φ₁ r) p' < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hφr_gt)]
      have hle_δ : u₁ ≤ p' + δ / 2 := min_le_right _ _
      linarith
    exact hδ_sub hdist ⟨q_r, ⟨hge, hqr_le_v⟩, hqr_eq⟩
  have hqr_T : q_r ∈ Icc 0 T₂ := ⟨hq'.1.le.trans hqr_ge_q', hqr_lt_mid.le.trans hq_mid_leT⟩
  refine ⟨ψ₂ q_r, hb.ψ_maps hqr_T, ?_⟩
  rw [hb.hpos _ (hb.ψ_maps hqr_T), hb.hφψ q_r hqr_T, hqr_eq, ← ha.hpos r hr1]

end IGBlueprint.Lib.N27_4
