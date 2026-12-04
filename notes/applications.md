# Applications (Section 5): how the certificates are reached

Decided in the round of 2026-12-04 (slot 3).

- Example 5.1 is proved directly with events of one observation
  (`hasFiniteBlockCertificates_of_iSup_lt`, `hasFiniteBlockCertificates_singleton_of_ne`), not
  through `corollary_3_6`: the implication it needs (separating sets give certificates) takes a few
  lines, and the example is then free of `sorry`. The countable generating π-system containing the
  whole space is Tau Ceti's `MeasurableSpace.exists_countable_isPiSystem_generateFrom`.
  `hasFiniteBlockCertificates_singleton_of_ne` is one implication of Corollary 3.6; the proof of
  `corollary_3_6` can use it.
- Examples 5.2 and 5.3 exhibit bounded scores, as the paper does, and go through `theorem_3_1`,
  condition (vi) to (iv), with `hasFiniteBlockCertificates_of_integral_ne_zero`: the step from
  scores to events needs the amplification over blocks that the proof of Theorem 3.1 builds, and
  that proof belongs to the power-one chapter. They are complete once `theorem_3_1` is.
