# Evidence fields for cross-project review

**Unsigned language proposal BFC-REVIEW-FIELDS-001.** A boolean in the wrong position of the review tuple has the right type. Ten single-missing-field controls catch an omitted check in the decision, while a mislabeled input can still come from a caller.

Ask BAIFAI for a closed set of named evidence kinds bound to one immutable trial ID. Accept the complete set in any order. Reject duplicates, missing kinds, substituted kinds and mixed trial identities before review. An unchecked receipt must confer no authority.

The [review function](../os_review.bfc) is an experimental local filter. It has no access to the signing authority, hardware or release process. It consumes independently established observations. The companion BAIFAI proposal has the same ID. The language change remains open.
