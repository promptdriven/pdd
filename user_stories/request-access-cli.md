# Request and check PDD Cloud access from the terminal

As a developer using a terminal or an agent, I want to request access with my GitHub sign-in, so that an admin can review the same application the website shows.

## Acceptance criteria

1. Running `pdd request-access --accept-terms --use-case business` for a first application submits explicit Terms acceptance for Business and reports pending review.
2. Running the submission from a noninteractive session without the consent flag refuses before submitting.
3. Running `pdd request-access --status` for a rejected application shows the reviewer’s reason without submitting a request.
4. Running `pdd request-access --wait` while pending reports the manual approval once it arrives without submitting a request.
5. Running `pdd setup` in a terminal without an application asks once to join the waitlist; on `y` it submits with the chosen use case (default personal) and shows the waitlist message with the Discord link; on any other answer it submits nothing.
6. Running `pdd setup` in a terminal with a pending, approved or rejected application shows that status and asks nothing; `pdd setup --yes`, `--update` and non-terminal runs make no access call.
